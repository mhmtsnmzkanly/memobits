use super::*;
use Declaration::*;

#[derive(Clone, Copy, PartialEq)]
enum Key {
    Unsigned,
    Signed,
    Text,
    Identity,
    Equality,
    Unspecified,
}
use Key::*;

#[derive(Clone, Copy)]
struct Collection {
    name: Name,
    key: Key,
    map: bool,
}
pub(super) fn basic() -> Vec<Declaration> {
    let mut items = vec![
        entry("MapEntry", vec!["V"], "u32", true),
        entry("KeyValueEntry", vec!["K", "V"], "K", false),
    ];
    for (name, map, key) in [
        ("Queue", false, Unspecified),
        ("IntSet", false, Unsigned),
        ("IntMap", true, Unsigned),
        ("Set", false, Unspecified),
        ("Map", true, Unspecified),
    ] {
        let c = Collection { name, map, key };
        items.push(c.record());
        if key == Unspecified && name != "Queue" {
            for key in [Text, Signed] {
                let concrete = Collection { key, ..c };
                items.push(Specialization(concrete.target(), concrete.operations()));
            }
        }
        if name == "IntMap" {
            items.push(Specialization(app(name, [ty("i32")]), vec![c.get_or()]));
        }
    }
    items
}
fn entry(name: Name, generics: Vec<Name>, key: Name, public_fields: bool) -> Declaration {
    Record {
        name,
        public: false,
        generics: generics.into_iter().map(Generic::Type).collect(),
        bound: None,
        fields: vec![("key", ty(key)), ("value", ty("V"))],
        public_fields,
        methods: vec![],
    }
}
pub(super) fn keys() -> Vec<Declaration> {
    let mut items = vec![];
    for (key, interface, set, map, operation, params, result, associated) in [
        (
            Identity,
            "KeyIdentity",
            "KeySet",
            "KeyMap",
            "key_id",
            vec![],
            "u32",
            vec![],
        ),
        (
            Equality,
            "KeyEquality",
            "EqSet",
            "EqMap",
            "key_eq",
            vec![("other", Borrow, ty("Other"))],
            "bool",
            vec!["Other"],
        ),
    ] {
        items.push(Interface(
            interface,
            associated,
            Method {
                public: false,
                ..method(operation, Borrow, params, ty(result), vec![])
            },
        ));
        items.push(
            Collection {
                name: set,
                map: false,
                key,
            }
            .record(),
        );
        items.push(
            Collection {
                name: map,
                map: true,
                key,
            }
            .record(),
        );
    }
    items
}
impl Collection {
    fn custom(self) -> bool {
        matches!(self.key, Identity | Equality)
    }
    fn element(self) -> Name {
        match self.key {
            Unsigned => "u32",
            Signed => "i32",
            Text => "string",
            _ if self.map => "K",
            _ => "T",
        }
    }
    fn mapped(self) -> Name {
        if matches!(self.key, Signed | Text) {
            "i32"
        } else {
            "V"
        }
    }
    fn args(self) -> Vec<Name> {
        match (self.map, self.key) {
            (false, Unsigned) => vec![],
            (true, Unsigned) => vec!["V"],
            (true, _) => vec![self.element(), self.mapped()],
            (false, _) => vec![self.element()],
        }
    }
    fn target(self) -> Ty {
        Ty::Named(self.name, self.args().into_iter().map(ty).collect())
    }
    fn slot(self) -> Ty {
        let k = ty(self.element());
        let v = ty(self.mapped());
        if !self.map {
            k
        } else if self.custom() {
            pair_type(k, v)
        } else if self.key == Unsigned {
            app("MapEntry", [v])
        } else {
            app("KeyValueEntry", [k, v])
        }
    }
    fn storage(self) -> Ty {
        app("List", [self.slot()])
    }
    fn field(self) -> Name {
        if self.map {
            "entries"
        } else {
            "items"
        }
    }
    fn list(self) -> Value {
        this().field(self.field())
    }
    fn at(self) -> Value {
        self.list().index(Var("i"))
    }
    fn key_at(self) -> Value {
        if !self.map {
            self.at()
        } else {
            self.at().field(if self.custom() { "0" } else { "key" })
        }
    }
    fn value_at(self) -> Value {
        self.at().field(if self.custom() { "1" } else { "value" })
    }
    fn record(self) -> Declaration {
        let mut args = vec![ty(self.element())];
        let mut loans = vec![self.key_at().borrow()];
        if self.map {
            args.push(ty(self.mapped()));
            loans.push(self.value_at().borrow());
        }
        let mut methods = vec![
            method(
                "clear",
                Share,
                vec![],
                None,
                vec![Eval(self.list().call("clear", []))],
            ),
            method(
                "try_reserve",
                Share,
                vec![owned("additional", "u32")],
                ty("bool"),
                vec![Result(self.list().call("try_reserve", [Var("additional")]))],
            ),
            method(
                "visit",
                Borrow,
                vec![visitor(args)],
                ty("bool"),
                visit(Number(0), self.list().call("len", []), loans),
            ),
            method(
                "shrink",
                Share,
                vec![],
                None,
                vec![Eval(self.list().call("shrink", []))],
            ),
        ];
        for name in ["capacity", "len"] {
            methods.push(method(
                name,
                Borrow,
                vec![],
                ty("u32"),
                vec![Result(self.list().call(name, []))],
            ));
        }
        if self.key != Unspecified || self.name == "Queue" {
            methods.extend(self.operations());
        }
        Record {
            name: self.name,
            public: true,
            generics: self.args().into_iter().map(Generic::Type).collect(),
            bound: match self.key {
                Identity => Some("KeyIdentity"),
                Equality => Some("KeyEquality"),
                _ => None,
            },
            fields: vec![(self.field(), self.storage())],
            public_fields: false,
            methods,
        }
    }
    fn operations(self) -> Vec<Method> {
        let (new, capacity) = if self.key == Signed {
            ("new_i32", "with_capacity_i32")
        } else {
            ("new", "with_capacity")
        };
        let make = |storage| Result(Value::Record(self.target(), vec![(self.field(), storage)]));
        let mut methods = vec![
            constructor(new, vec![], self.target(), vec![make(Value::EmptyList)]),
            constructor(
                capacity,
                vec![owned("n", "u32")],
                self.target(),
                vec![
                    Bind(
                        "storage",
                        Some(self.storage()),
                        Value::Associated("List", "with_capacity", vec![Var("n")]),
                    ),
                    make(Var("storage")),
                ],
            ),
        ];
        if self.name == "Queue" {
            methods.extend([
                method(
                    "enqueue",
                    Share,
                    vec![owned("value", "T")],
                    None,
                    vec![Eval(self.list().call("push", [Var("value")]))],
                ),
                method(
                    "try_enqueue",
                    Share,
                    vec![owned("value", "T")],
                    optional(ty("T")),
                    vec![Result(self.list().call("try_push", [Var("value")]))],
                ),
                method(
                    "dequeue",
                    Share,
                    vec![],
                    optional(ty("T")),
                    vec![
                        guard(self.list().call("len", []).binary("==", Number(0)), none()),
                        Result(some(self.list().call("remove", [Number(0)]))),
                    ],
                ),
            ]);
            return methods;
        }
        methods.push(method(
            "contains",
            Borrow,
            vec![self.query()],
            ty("bool"),
            self.search(vec![ret(Bool(true))], Bool(false)),
        ));
        methods.push(method(
            "remove",
            Share,
            vec![self.query()],
            ty("bool"),
            self.search(
                vec![
                    Eval(self.list().call("remove", [Var("i")])),
                    ret(Bool(true)),
                ],
                Bool(false),
            ),
        ));
        let removed = self.list().call("remove", [Var("i")]);
        // Move a value out of the temporary entry before binding it.
        let (taken, result) = if self.map && !self.custom() {
            (removed.field("value"), ty(self.mapped()))
        } else {
            (removed, self.slot())
        };
        methods.push(method(
            "take",
            Share,
            vec![self.query()],
            optional(result),
            self.search(vec![ret(some(taken))], none()),
        ));
        if self.map {
            methods.extend([self.put(false), self.put(true)]);
            if self.custom() {
                methods.push(self.retry_entry());
            } else if self.key != Unsigned {
                methods.push(self.get_or());
            }
            methods.extend(self.map_access());
        } else {
            methods.extend(self.insert());
        }
        methods
    }
    fn query(self) -> Param {
        let access = if matches!(self.key, Signed | Unsigned) {
            Own
        } else {
            Borrow
        };
        (
            if self.map || self.custom() {
                "key"
            } else {
                "value"
            },
            access,
            ty(self.element()),
        )
    }
    fn search(self, hit: Vec<Step>, miss: Value) -> Vec<Step> {
        let mut body = self.scan(hit, false);
        body.push(Result(miss));
        body
    }
    fn scan(self, hit: Vec<Step>, owned_key: bool) -> Vec<Step> {
        let query = || Var(self.query().0);
        let mut body = vec![];
        let equal = match self.key {
            Identity => {
                let identity = |v: Value| {
                    Value::Call(Box::new(v.field("key_id")), vec![], Some("KeyIdentity"))
                };
                body.push(bind("identity", identity(query())));
                identity(self.key_at()).binary("==", Var("identity"))
            }
            Equality => Value::Call(
                Box::new(self.key_at().field("key_eq")),
                vec![if owned_key { query().borrow() } else { query() }],
                Some("KeyEquality"),
            ),
            Text => self
                .key_at()
                .call("len", [])
                .binary("==", query().call("len", []))
                .binary(
                    "&&",
                    self.key_at().call(
                        "starts_with",
                        [if owned_key { query().borrow() } else { query() }],
                    ),
                ),
            _ => self.key_at().binary("==", query()),
        };
        body.push(ForIndex(
            Number(0),
            self.list().call("len", []),
            vec![When(equal, hit)],
        ));
        body
    }
    fn get_or(self) -> Method {
        method(
            "get_or",
            Borrow,
            vec![self.query(), owned("fallback", "i32")],
            ty("i32"),
            self.search(vec![ret(self.value_at())], Var("fallback")),
        )
    }
    fn insert(self) -> [Method; 2] {
        let params = || vec![owned("value", self.element())];
        let scalar = matches!(self.key, Signed | Unsigned);
        let duplicate = || {
            this().call(
                "contains",
                [if scalar {
                    Var("value")
                } else {
                    Var("value").borrow()
                }],
            )
        };
        let rejected = bind("rejected", self.list().call("try_push", [Var("value")]));
        let (result, body) = if scalar {
            (
                optional(ty("bool")),
                vec![
                    guard(duplicate(), some(Bool(false))),
                    rejected,
                    guard(Var("rejected").call("is_some", []), none()),
                    Result(some(Bool(true))),
                ],
            )
        } else {
            (
                pair_type(ty("bool"), optional(ty(self.element()))),
                vec![
                    guard(duplicate(), pair(Bool(false), none())),
                    rejected,
                    bind("accepted", Var("rejected").call("is_none", [])),
                    Result(pair(Var("accepted"), Var("rejected"))),
                ],
            )
        };
        [
            method(
                "insert",
                Share,
                params(),
                ty("bool"),
                vec![
                    guard(duplicate(), Bool(false)),
                    Eval(self.list().call("push", [Var("value")])),
                    Result(Bool(true)),
                ],
            ),
            method("try_insert", Share, params(), result, body),
        ]
    }
    fn put(self, fallible: bool) -> Method {
        // Replacement keeps the first key. Reserve before moving either owner.
        let mut body = self.scan(
            vec![
                Assign(self.value_at(), "=", Var("value")),
                Return(fallible.then(none)),
            ],
            true,
        );
        let entry = || pair(Var("key"), Var("value"));
        let result = fallible.then(|| {
            let (t, rejected) = if self.custom() {
                (self.slot(), entry())
            } else if self.key == Text {
                (ty("string"), Var("key"))
            } else {
                (ty(self.mapped()), Var("value"))
            };
            body.push(guard(
                self.list().call("try_reserve", [Number(1)]).not(),
                some(rejected),
            ));
            optional(t)
        });
        let slot = if self.custom() {
            entry()
        } else {
            Value::Record(
                self.slot(),
                vec![("key", Var("key")), ("value", Var("value"))],
            )
        };
        body.push(Eval(self.list().call("push", [slot])));
        if fallible {
            body.push(Result(none()));
        }
        method(
            if fallible { "try_put" } else { "put" },
            Share,
            vec![owned("key", self.element()), owned("value", self.mapped())],
            result,
            body,
        )
    }
    fn retry_entry(self) -> Method {
        method(
            "try_insert_entry",
            Share,
            vec![("pending", Own, optional(self.slot()))],
            optional(self.slot()),
            vec![
                bind("pair", Var("pending").checked()),
                guard(
                    this().call("contains", [Var("pair").field("0").borrow()]),
                    some(Var("pair")),
                ),
                Result(self.list().call("try_push", [Var("pair")])),
            ],
        )
    }

    fn map_access(self) -> Vec<Method> {
        let mut methods = vec![];
        for (name, access, callback, loan) in [
            ("read", Borrow, "reader", "borrow"),
            ("update", Share, "writer", "share"),
        ] {
            let f = Ty::Callback(vec![(access, ty(self.mapped()))], Box::new(ty("R")));
            let call = Var(callback).invoke([self.value_at().call(loan, [])]);
            methods.push(Method {
                generics: vec![Generic::Type("R")],
                ..method(
                    name,
                    access,
                    vec![self.query(), (callback, Borrow, f)],
                    optional(ty("R")),
                    self.search(vec![ret(some(call))], none()),
                )
            });
        }
        methods
    }
}
