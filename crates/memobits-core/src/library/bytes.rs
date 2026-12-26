use super::*;

fn offset(n: Name) -> Value {
    this().field(n)
}
fn array() -> Ty {
    Ty::Array(Box::new(ty("u8")), "N")
}
fn range(name: Name, start: Name, methods: Vec<Method>) -> Declaration {
    Declaration::Record {
        name,
        public: true,
        generics: vec![Generic::Size("N")],
        bound: None,
        fields: vec![(start, ty("u32")), ("end", ty("u32"))],
        public_fields: false,
        methods,
    }
}
fn length(name: Name, start: Name) -> Method {
    method(
        name,
        Borrow,
        vec![],
        ty("u32"),
        vec![Result(offset("end").binary("-", offset(start)))],
    )
}
pub(super) fn build() -> Vec<Declaration> {
    let view = || app("ByteView", [ty("N")]);
    let cursor = || app("ByteCursor", [ty("N")]);
    let bytes = || ("bytes", Borrow, array());
    let read = |index| Var("bytes").index(index);
    let methods = vec![
        constructor(
            "all",
            vec![],
            ty("Self"),
            vec![Result(Value::Record(
                view(),
                vec![("start", Number(0)), ("end", Var("N"))],
            ))],
        ),
        constructor(
            "new",
            vec![owned("start", "u32"), owned("end", "u32")],
            optional(ty("Self")),
            vec![
                guard(
                    Var("start")
                        .binary(">", Var("end"))
                        .binary("||", Var("end").binary(">", Var("N"))),
                    none(),
                ),
                Result(some(Value::Record(
                    view(),
                    vec![("start", Var("start")), ("end", Var("end"))],
                ))),
            ],
        ),
        length("len", "start"),
        method(
            "is_empty",
            Borrow,
            vec![],
            ty("bool"),
            vec![Result(offset("start").binary("==", offset("end")))],
        ),
        method(
            "slice",
            Borrow,
            vec![owned("start", "u32"), owned("end", "u32")],
            optional(ty("Self")),
            vec![
                guard(
                    Var("start")
                        .binary(">", Var("end"))
                        .binary("||", Var("end").binary(">", this().call("len", []))),
                    none(),
                ),
                Result(some(Value::Record(
                    view(),
                    vec![
                        ("start", offset("start").binary("+", Var("start"))),
                        ("end", offset("start").binary("+", Var("end"))),
                    ],
                ))),
            ],
        ),
        method(
            "get",
            Borrow,
            vec![bytes(), owned("index", "u32")],
            optional(ty("u8")),
            vec![
                guard(Var("index").binary(">=", this().call("len", [])), none()),
                Result(some(read(offset("start").binary("+", Var("index"))))),
            ],
        ),
        method(
            "visit",
            Borrow,
            vec![bytes(), visitor(vec![ty("u8")])],
            ty("bool"),
            visit(
                offset("start"),
                offset("end"),
                vec![read(Var("i")).borrow()],
            ),
        ),
        byte_search(),
        Method {
            generics: vec![Generic::Size("M")],
            ..method(
                "copy_to",
                Borrow,
                vec![
                    bytes(),
                    ("destination", Share, Ty::Array(Box::new(ty("u8")), "M")),
                    owned("offset", "u32"),
                ],
                ty("bool"),
                vec![
                    guard(Var("offset").binary(">", Var("M")), Bool(false)),
                    guard(
                        this()
                            .call("len", [])
                            .binary(">", Var("M").binary("-", Var("offset"))),
                        Bool(false),
                    ),
                    ForIndex(
                        Number(0),
                        this().call("len", []),
                        vec![Assign(
                            Var("destination").index(Var("offset").binary("+", Var("i"))),
                            "=",
                            read(offset("start").binary("+", Var("i"))),
                        )],
                    ),
                    Result(Bool(true)),
                ],
            )
        },
        Method {
            generics: vec![Generic::Size("M")],
            ..method(
                "matches",
                Borrow,
                vec![
                    bytes(),
                    ("other", Borrow, Ty::Array(Box::new(ty("u8")), "M")),
                    owned("offset", "u32"),
                ],
                ty("bool"),
                vec![
                    guard(Var("offset").binary(">", Var("M")), Bool(false)),
                    guard(
                        this()
                            .call("len", [])
                            .binary(">", Var("M").binary("-", Var("offset"))),
                        Bool(false),
                    ),
                    ForIndex(
                        Number(0),
                        this().call("len", []),
                        vec![guard(
                            read(offset("start").binary("+", Var("i"))).binary(
                                "!=",
                                Var("other").index(Var("offset").binary("+", Var("i"))),
                            ),
                            Bool(false),
                        )],
                    ),
                    Result(Bool(true)),
                ],
            )
        },
        method(
            "cursor",
            Borrow,
            vec![],
            cursor(),
            vec![Result(Value::Record(
                cursor(),
                vec![("next", offset("start")), ("end", offset("end"))],
            ))],
        ),
    ];
    let mut operations = vec![length("remaining", "next"), word(false), word(true)];
    for (t, width, little, read, write) in [
        ("u8", 1, true, "read_u8", "write_u8"),
        ("u16", 2, true, "read_u16_le", "write_u16_le"),
        ("u16", 2, false, "read_u16_be", "write_u16_be"),
        ("u32", 4, true, "read_u32_le", "write_u32_le"),
        ("u32", 4, false, "read_u32_be", "write_u32_be"),
        ("u64", 8, true, "read_u64_le", "write_u64_le"),
        ("u64", 8, false, "read_u64_be", "write_u64_be"),
    ] {
        let load = this().call("read_word", [Var("data"), Number(width), Bool(little)]);
        let (body, value) = if width == 8 {
            (vec![Result(load)], Var("value"))
        } else {
            (
                vec![
                    bind("value", load.checked()),
                    Result(some(Var("value").cast(t))),
                ],
                Var("value").cast("u64"),
            )
        };
        operations.push(method(
            read,
            Share,
            vec![("data", Borrow, array())],
            optional(ty(t)),
            body,
        ));
        operations.push(method(
            write,
            Share,
            vec![("data", Share, array()), owned("value", t)],
            ty("bool"),
            vec![Result(this().call(
                "write_word",
                [Var("data"), Number(width), Bool(little), value],
            ))],
        ));
    }
    vec![
        range("ByteView", "start", methods),
        range("ByteCursor", "next", operations),
        embedded_view(),
    ]
}

// Return offsets relative to the view, even when it starts inside the array.
fn byte_search() -> Method {
    method(
        "find",
        Borrow,
        vec![("bytes", Borrow, array()), owned("needle", "u8")],
        optional(ty("u32")),
        vec![
            ForIndex(
                offset("start"),
                offset("end"),
                vec![guard(
                    Var("bytes").index(Var("i")).binary("==", Var("needle")),
                    some(Var("i").binary("-", offset("start"))),
                )],
            ),
            Result(none()),
        ],
    )
}

// Check the entire transfer before the first access. Only the fixed-width
// operations above supply widths, so every shift fits in a u64.
fn word(write: bool) -> Method {
    let mut params = vec![
        ("data", if write { Share } else { Borrow }, array()),
        owned("width", "u32"),
        owned("little", "bool"),
    ];
    let mut body = vec![guard(
        Var("width").binary(">", this().call("remaining", [])),
        if write { Bool(false) } else { none() },
    )];
    let slot = Var("data").index(offset("next").binary("+", Var("i")));
    let shift = Value::Select(
        Box::new(Var("little")),
        Box::new(Var("i")),
        Box::new(Var("width").binary("-", Number(1)).binary("-", Var("i"))),
    )
    .binary("*", Number(8));
    let (name, result, step, success) = if write {
        params.push(owned("value", "u64"));
        (
            "write_word",
            ty("bool"),
            Assign(
                slot,
                "=",
                Var("value")
                    .binary(">>", shift)
                    .binary("&", Number(255))
                    .cast("u8"),
            ),
            Bool(true),
        )
    } else {
        body.push(Accumulator("value", ty("u64"), Number(0)));
        (
            "read_word",
            optional(ty("u64")),
            Assign(Var("value"), "|=", slot.cast("u64").binary("<<", shift)),
            some(Var("value")),
        )
    };
    body.extend([
        ForIndex(Number(0), Var("width"), vec![step]),
        Assign(offset("next"), "+=", Var("width")),
        Result(success),
    ]);
    Method {
        public: false,
        ..method(name, Share, params, result, body)
    }
}

fn embedded_view() -> Declaration {
    let record =
        |start, end| Value::Record(ty("EmbeddedByteView"), vec![("start", start), ("end", end)]);
    let bytes = || ("bytes", Own, ty("EmbeddedBytes"));
    let size = || Var("bytes").call("len", []);
    let byte = |index| {
        Value::Coalesce(
            Box::new(Var("bytes").call("byte_at", [index])),
            Box::new(Number(0).cast("u8")),
        )
    };
    let index = || offset("start").binary("+", Var("index"));
    let len = || this().call("len", []);
    let mut methods = vec![
        constructor(
            "all",
            vec![bytes()],
            ty("Self"),
            vec![Result(record(Number(0), size()))],
        ),
        constructor(
            "new",
            vec![bytes(), owned("start", "u32"), owned("end", "u32")],
            optional(ty("Self")),
            vec![
                guard(
                    Var("start")
                        .binary(">", Var("end"))
                        .binary("||", Var("end").binary(">", size())),
                    none(),
                ),
                Result(some(record(Var("start"), Var("end")))),
            ],
        ),
        length("len", "start"),
        method(
            "is_empty",
            Borrow,
            vec![],
            ty("bool"),
            vec![Result(offset("start").binary("==", offset("end")))],
        ),
        method(
            "slice",
            Borrow,
            vec![owned("start", "u32"), owned("end", "u32")],
            optional(ty("Self")),
            vec![
                guard(
                    Var("start")
                        .binary(">", Var("end"))
                        .binary("||", Var("end").binary(">", len())),
                    none(),
                ),
                Result(some(record(
                    offset("start").binary("+", Var("start")),
                    offset("start").binary("+", Var("end")),
                ))),
            ],
        ),
        method(
            "get",
            Borrow,
            vec![bytes(), owned("index", "u32")],
            optional(ty("u8")),
            vec![
                guard(
                    Var("index")
                        .binary(">=", len())
                        .binary("||", offset("end").binary(">", size())),
                    none(),
                ),
                Result(Var("bytes").call("byte_at", [index()])),
            ],
        ),
    ];
    let array = || Ty::Array(Box::new(ty("u8")), "N");
    methods.push(Method {
        generics: vec![Generic::Size("N")],
        ..method(
            "copy_to",
            Borrow,
            vec![
                bytes(),
                ("destination", Share, array()),
                owned("offset", "u32"),
            ],
            ty("bool"),
            vec![
                guard(
                    offset("end")
                        .binary(">", size())
                        .binary("||", Var("offset").binary(">", Var("N"))),
                    Bool(false),
                ),
                guard(
                    len().binary(">", Var("N").binary("-", Var("offset"))),
                    Bool(false),
                ),
                ForIndex(
                    Number(0),
                    len(),
                    vec![Assign(
                        Var("destination").index(Var("offset").binary("+", Var("i"))),
                        "=",
                        byte(offset("start").binary("+", Var("i"))),
                    )],
                ),
                Result(Bool(true)),
            ],
        )
    });
    methods.push(Method {
        generics: vec![Generic::Size("N")],
        ..method(
            "matches",
            Borrow,
            vec![bytes(), ("other", Borrow, array()), owned("offset", "u32")],
            ty("bool"),
            vec![
                guard(
                    offset("end")
                        .binary(">", size())
                        .binary("||", Var("offset").binary(">", Var("N"))),
                    Bool(false),
                ),
                guard(
                    len().binary(">", Var("N").binary("-", Var("offset"))),
                    Bool(false),
                ),
                ForIndex(
                    Number(0),
                    len(),
                    vec![guard(
                        byte(offset("start").binary("+", Var("i"))).binary(
                            "!=",
                            Var("other").index(Var("offset").binary("+", Var("i"))),
                        ),
                        Bool(false),
                    )],
                ),
                Result(Bool(true)),
            ],
        )
    });
    Declaration::Record {
        name: "EmbeddedByteView",
        public: true,
        generics: vec![],
        bound: None,
        fields: vec![("start", ty("u32")), ("end", ty("u32"))],
        public_fields: false,
        methods,
    }
}
