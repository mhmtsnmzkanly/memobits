//! Compiler-owned operations composed from existing checked primitives.
//! The frontend supplies locations and lowers these into ordinary generic items.
mod bytes;
mod collections;
pub mod permissions;

pub const COLLECTIONS: &str = "$core_collections";

pub struct Module {
    pub path: &'static str,
    pub label: &'static str,
    pub names: &'static [&'static str],
    pub build: fn() -> Vec<Declaration>,
}

pub static MODULES: [Module; 3] = [
    Module {
        path: COLLECTIONS,
        label: "Core collections",
        names: &["Queue", "IntSet", "IntMap", "Map", "Set"],
        build: collections::basic,
    },
    Module {
        path: "$core_keys",
        label: "Core key collections",
        names: &[
            "KeyIdentity",
            "KeySet",
            "KeyMap",
            "KeyEquality",
            "EqSet",
            "EqMap",
        ],
        build: collections::keys,
    },
    Module {
        path: "$core_byte_io",
        label: "Core byte I/O",
        names: &["ByteView", "ByteCursor", "EmbeddedByteView"],
        build: bytes::build,
    },
];

pub fn lookup(path: &str) -> Option<&'static Module> {
    MODULES.iter().find(|module| module.path == path)
}

pub fn split(path: &str) -> Option<(&'static Module, &str)> {
    let (module, item) = path.split_once("::")?;
    Some((lookup(module)?, item))
}

type Name = &'static str;
#[derive(Clone, Copy)]
pub enum Access {
    Own,
    Borrow,
    Share,
}
use Access::*;

#[derive(Clone)]
pub enum Ty {
    Array(Box<Ty>, Name),
    Named(Name, Vec<Ty>),
    Pair(Box<Ty>, Box<Ty>),
    Callback(Vec<(Access, Ty)>, Box<Ty>),
}
fn ty(n: Name) -> Ty {
    app(n, [])
}
fn app<const N: usize>(n: Name, args: [Ty; N]) -> Ty {
    Ty::Named(n, args.into())
}
fn optional(t: Ty) -> Ty {
    app("?", [t])
}
fn pair_type(a: Ty, b: Ty) -> Ty {
    Ty::Pair(Box::new(a), Box::new(b))
}
fn visitor(args: Vec<Ty>) -> Param {
    (
        "visitor",
        Share,
        Ty::Callback(
            args.into_iter().map(|t| (Borrow, t)).collect(),
            Box::new(ty("bool")),
        ),
    )
}
type Param = (Name, Access, Ty);
fn owned(n: Name, t: Name) -> Param {
    (n, Own, ty(t))
}
#[derive(Clone, Copy)]
pub enum Generic {
    Type(Name),
    Size(Name),
}
pub enum Declaration {
    Record {
        name: Name,
        public: bool,
        generics: Vec<Generic>,
        bound: Option<Name>,
        fields: Vec<(Name, Ty)>,
        public_fields: bool,
        methods: Vec<Method>,
    },
    Specialization(Ty, Vec<Method>),
    Interface(Name, Vec<Name>, Method),
}
pub struct Method {
    pub name: Name,
    pub public: bool,
    pub receiver: Option<Access>,
    pub generics: Vec<Generic>,
    pub parameters: Vec<Param>,
    pub result: Option<Ty>,
    pub body: Vec<Step>,
}
fn method(
    name: Name,
    receiver: Access,
    parameters: Vec<Param>,
    result: impl Into<Option<Ty>>,
    body: Vec<Step>,
) -> Method {
    Method {
        name,
        public: true,
        receiver: Some(receiver),
        generics: vec![],
        parameters,
        result: result.into(),
        body,
    }
}
fn constructor(name: Name, parameters: Vec<Param>, result: Ty, body: Vec<Step>) -> Method {
    Method {
        receiver: None,
        ..method(name, Own, parameters, result, body)
    }
}

/// A method body ends in a result or completes with Unit.
pub enum Step {
    Accumulator(Name, Ty, Value),
    Bind(Name, Option<Ty>, Value),
    Assign(Value, Name, Value),
    Eval(Value),
    Return(Option<Value>),
    When(Value, Vec<Step>),
    ForIndex(Value, Value, Vec<Step>),
    Result(Value),
}
use Step::*;
fn ret(v: Value) -> Step {
    Return(Some(v))
}
fn bind(name: Name, v: Value) -> Step {
    Bind(name, None, v)
}
fn guard(cond: Value, v: Value) -> Step {
    When(cond, vec![ret(v)])
}

pub enum Value {
    Unit,
    Binding(String),
    Select(Box<Value>, Box<Value>, Box<Value>),
    Var(Name),
    Number(u64),
    Bool(bool),
    EmptyList,
    Field(Box<Value>, Name),
    Index(Box<Value>, Box<Value>),
    Associated(Name, Name, Vec<Value>),
    Call(Box<Value>, Vec<Value>, Option<Name>),
    Binary(Box<Value>, Name, Box<Value>),
    Not(Box<Value>),
    Cast(Box<Value>, Ty),
    Propagate(Box<Value>),
    Coalesce(Box<Value>, Box<Value>),
    Record(Ty, Vec<(Name, Value)>),
    Pair(Box<Value>, Box<Value>),
}
use Value::{Bool, Number, Var};
impl Value {
    fn field(self, name: Name) -> Self {
        Self::Field(Box::new(self), name)
    }
    fn index(self, i: Self) -> Self {
        Self::Index(Box::new(self), Box::new(i))
    }
    fn call<const N: usize>(self, name: Name, args: [Self; N]) -> Self {
        self.field(name).invoke(args)
    }
    fn invoke<const N: usize>(self, args: [Self; N]) -> Self {
        Self::Call(Box::new(self), args.into(), None)
    }
    fn binary(self, op: Name, rhs: Self) -> Self {
        Self::Binary(Box::new(self), op, Box::new(rhs))
    }
    fn not(self) -> Self {
        Self::Not(Box::new(self))
    }
    fn borrow(self) -> Self {
        self.call("borrow", [])
    }
    fn cast(self, t: Name) -> Self {
        Self::Cast(Box::new(self), ty(t))
    }
    fn checked(self) -> Self {
        Self::Propagate(Box::new(self))
    }
}
fn this() -> Value {
    Var("self")
}
fn some(v: Value) -> Value {
    Var("Some").invoke([v])
}
fn none() -> Value {
    Var("None")
}
fn pair(a: Value, b: Value) -> Value {
    Value::Pair(Box::new(a), Box::new(b))
}
fn visit(start: Value, end: Value, args: Vec<Value>) -> Vec<Step> {
    vec![
        ForIndex(
            start,
            end,
            vec![guard(
                Value::Call(Box::new(Var("visitor")), args, None).not(),
                Bool(false),
            )],
        ),
        Result(Bool(true)),
    ]
}
