# Memobits language feature inventory

Look up a feature here, then follow its evidence
link to a representative test or example. The [rules](rules.md) define the
intended behavior. [Known limits](known-limits.md) describes current gaps
and workarounds. The [roadmap](../roadmap.md#work-list) tracks completed work
and deferred decisions.

## Reading the inventory

- **Shipped** means the stated scope works from source to execution, or
  through the named tool. **Partial** means a working subset has known gaps.
- **Accepted** records a design decision awaiting implementation. **Planned**
  identifies scheduled work. **Open** requires a decision.
- **Deferred** is on hold. **Rejected** would require a new decision.
  **Superseded** identifies a design replaced by a later one.

Keep IDs stable. For Shipped and Partial rows, link to a named guide test,
a Rust test or suite, or an example README with checked output. CI verifies
the references. Run the tests to verify behavior. For example, to try the
source-order case from the repository root with a built CLI, run

```sh
target/debug/mb test --project examples/guide/project.toml named_arguments_evaluate_in_source_order
```

## Language surface and execution order

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| LANG-01 | Shipped | Module imports, declarations, expressions and source diagnostics. | [basics](../../examples/topics/basics/README.md) |
| LANG-02 | Shipped | `let` and `var`, including groups with inferred or explicit types. Multiple assignment preserves types and stages all values before writing. | [multiple_assignment](../../examples/guide/src/ownership.mb), [grouped_bindings](../../examples/guide/src/ownership.mb), [access_modes_and_owners](../../examples/guide/src/functions.mb) |
| LANG-03 | Shipped | Direct calls, recursion, parameter modes and tail results. | [nested_closures_and_recursion_through_helpers](../../examples/guide/src/functions.mb) |
| LANG-04 | Shipped | Boolean conditions and compatible branches, including diverging arms. | [diverging_branches](../../examples/guide/src/enums_outcomes.mb) |
| LANG-05 | Shipped | `loop`, targeted and unlabelled `break` and `continue`, and integer range values with optional positive steps and reverse traversal in loops. | [range_values](../../examples/guide/src/numbers.mb), [stepped_ranges](../../examples/guide/src/numbers.mb), [labelled_loop_exits](../../examples/guide/src/numbers.mb), [range_loops](../../examples/guide/src/numbers.mb) |
| LANG-06 | Shipped | Result `defaults` expressions run only on a valueless exit. | [lazy_function_result_defaults](../../examples/guide/src/functions.mb) |
| LANG-07 | Shipped | `try` on options and results with a handler or compatible propagation. | [try_else_tail_and_unit_statement](../../examples/guide/src/enums_outcomes.mb) |
| LANG-08 | Shipped | Expression bodies with `=>` for functions, methods, tests and anonymous functions. | [expression_body_test_fn](../../examples/guide/src/functions.mb) |
| LANG-25 | Shipped | Read-only zero-based loop ordinal independent of source positions. | [loop_counter_counts_body_entries](../../examples/guide/src/numbers.mb) |
| LANG-26 | Shipped | Bounded integer and boolean constant functions. | [constant_functions_share_checked_arithmetic](../../examples/guide/src/numbers.mb) |
| LANG-27 | Shipped | Grouped module constants with shared visibility. | [grouped_constants_allow_forward_references](../../examples/guide/src/numbers.mb) |
| LANG-28 | Shipped | Collection membership and negated membership. | [membership_borrows_the_collection](../../examples/guide/src/collections.mb) |
| LANG-09 | Shipped | `loop if` checks a boolean before each iteration. | [conditional_loop_if_cleanup_and_loans](../../examples/guide/src/numbers.mb) |
| LANG-10 | Shipped | Payload-free enum values copy and compare by tag by default. | [payload_free_enum_equality_compares_variants](../../examples/guide/src/aggregates.mb) |
| LANG-11 | Shipped | Associated functions in inherent extensions, called as `Type::name(...)`. | [associated_function_builds_a_value](../../examples/guide/src/aggregates.mb) |
| LANG-12 | Shipped | String literals passed directly to `borrow string` parameters. | [literals_pass_in_every_borrow_string_position](../../examples/guide/src/text.mb) |
| LANG-13 | Shipped | Numeric suffixes including decimal `f` for `f32`, `char as u32` and checked `char::from_u32`. | [float_shorthand](../../examples/guide/src/numbers.mb), [numeric_literal_suffixes](../../examples/guide/src/numbers.mb), [char_from_u32_round_trips_through_as_u32](../../examples/guide/src/text.mb) |
| LANG-14 | Shipped | Postfix `?` propagates absence or a compatible error. | [postfix_propagate_option](../../examples/guide/src/enums_outcomes.mb), [postfix_propagate_result](../../examples/guide/src/enums_outcomes.mb) |
| LANG-15 | Shipped | Module-level constant arrays, repetition and lookup. | [const_array_nested_and_repeat](../../examples/guide/src/numbers.mb) |
| LANG-16 | Shipped | Non-consuming option and outcome predicates. | [predicates_leave_the_receiver_usable](../../examples/guide/src/enums_outcomes.mb) |
| LANG-17 | Partial | Named arguments and default parameters on direct functions (L01, L02). Explicit arguments evaluate once in written order. Omitted owned record arguments on non-generic direct functions can use a fresh record literal in declaration scope. | [owned_record_parameter_defaults](../../examples/guide/src/functions.mb), [named_and_default_parameters](../../examples/guide/src/functions.mb), [named_arguments_evaluate_in_source_order](../../examples/guide/src/functions.mb) |
| LANG-18 | Shipped | Optional access `?.` (L15) skips the remaining chain on absence. `??` (L14) evaluates its fallback only on absence. | [optional_chaining_fields_methods_and_short_circuit](../../examples/guide/src/enums_outcomes.mb), [optional_coalescing](../../examples/guide/src/enums_outcomes.mb), [optional_integer_methods](../../examples/guide/src/numbers.mb) |
| LANG-19 | Shipped | Field shorthand, owned record updates and explicit constructors. | [field_shorthand_moves_owners_and_copies_scalars](../../examples/guide/src/aggregates.mb), [record_update_expressions](../../examples/guide/src/aggregates.mb), [explicit_record_constructor](../../examples/guide/src/aggregates.mb) |
| LANG-20 | Shipped | Contextual payloads, conditional and repeated patterns, diverging fallback and lazy `??=`. | [expected_enum_selects_payload](../../examples/guide/src/enums_outcomes.mb), [conditional_payload_bindings](../../examples/guide/src/enums_outcomes.mb), [repeated_payload_bindings](../../examples/guide/src/enums_outcomes.mb), [pattern_binding_fallback](../../examples/guide/src/enums_outcomes.mb), [lazy_optional_assignment](../../examples/guide/src/enums_outcomes.mb) |
| LANG-21 | Shipped | Indexed iteration over arrays and List. | [indexed_collection_iteration](../../examples/guide/src/collections.mb) |
| LANG-22 | Shipped | Range membership and numeric constants. | [range_membership](../../examples/guide/src/numbers.mb), [numeric_type_constants](../../examples/guide/src/numbers.mb) |
| LANG-23 | Shipped | Associated constants and structural patterns on non-generic owners. | [associated_color_constants](../../examples/guide/src/enums_outcomes.mb) |
| LANG-24 | Shipped | Bounded construction, qualified members, interface constants and generic interfaces with simple type arguments. | [construct_through_a_bound](../../examples/guide/src/generics.mb), [qualified_interface_members](../../examples/guide/src/generics.mb), [interface_constants](../../examples/guide/src/generics.mb), [generic_interface_selection](../../examples/guide/src/generics.mb) |

## Types, numerics and functions as values

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| TYPE-01 | Shipped | Boolean, integer, floating-point, character and Unit values. Unconstrained numeric literals default to `i32` or `f64`. | [numbers](../../examples/guide/src/numbers.mb) |
| TYPE-02 | Shipped | Nominal structs, enums, aliases and trailing extensions. | [trailing_enum_extension](../../examples/guide/src/enums_outcomes.mb) |
| TYPE-03 | Partial | Single-owner `Box<T>`, `unbox`, recursive types and receiver forwarding. No entry export of a box. | [boxes_hold_recursive_types](../../examples/guide/src/collections.mb) |
| TYPE-04 | Shipped | Non-generic bodyless types retain distinct identities and construct with `Token()`. | [bodyless_values](../../examples/guide/src/aggregates.mb), [tests](../../crates/memobits-cli/tests/bodyless_values.rs) |
| TYPE-05 | Shipped | Ordered tuples, chained ordinals, labels and whole-owner destructuring. | [nested_owned_slot_projection](../../examples/guide/src/tuples.mb), [tests](../../crates/memobits-cli/tests/d2_tuple_acceptance.rs) |
| TYPE-06 | Shipped | Nonempty records use the expected nominal struct or an anonymous shape. Explicit fields evaluate in written order. | [contextual_record_literals](../../examples/guide/src/aggregates.mb), [anonymous_shapes](../../examples/guide/src/aggregates.mb) |
| NUM-01 | Shipped | Checked integer arithmetic. Proven violations fail at compilation, dynamic violations trap. | [checked_arithmetic](../../examples/guide/src/numbers.mb) |
| NUM-02 | Shipped | Floating-point arithmetic, square root, rounding, comparison and classification for both widths. | [tests](../../crates/memobits-cli/tests/f3_floats.rs) |
| NUM-03 | Shipped | Wrapping, overflowing and saturating integer methods. | [wrapping_arithmetic](../../examples/guide/src/numbers.mb), [overflowing_arithmetic](../../examples/guide/src/numbers.mb), [saturating_arithmetic](../../examples/guide/src/numbers.mb) |
| NUM-04 | Shipped | Explicit `as` casts between integer and floating-point types. | [numeric_casts](../../examples/guide/src/numbers.mb) |
| NUM-05 | Shipped | Integer bitwise operations and shifts across widths. | [bit_operations_on_every_width](../../examples/guide/src/numbers.mb) |
| NUM-06 | Shipped | Bitwise compound assignments and primitive integer complement. | [bitwise_complement](../../examples/guide/src/numbers.mb), [tests](../../crates/memobits-cli/tests/g8_complement_self.rs) |
| NUM-07 | Shipped | Postfix increment and decrement statements use compound assignment with integer one. | [postfix_updates](../../examples/guide/src/numbers.mb), [tests](../../crates/memobits-cli/tests/postfix_updates.rs) |
| FN-01 | Partial | Function values move. Closures may capture loans or own their environment. No exported function values. | [function_values_are_move_only_and_lent](../../examples/guide/src/functions.mb), [closures_capture_by_borrow_and_share](../../examples/guide/src/functions.mb) |
| FN-02 | Shipped | `Self` in extensions denotes the extended type, including generic arguments. | [self_in_extend_blocks](../../examples/guide/src/generics.mb) |

## Interfaces, extensions, generics and host capabilities

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| IFACE-01 | Shipped | Core and user interfaces share extension lookup and generic bounds. | [generic_extend_and_interface_extend_with_bounds](../../examples/guide/src/generics.mb) |
| IFACE-02 | Shipped | Owned, borrowed and shared receivers follow ordinary access rules. | [standalone_extend_receiver_modes_and_self](../../examples/guide/src/generics.mb) |
| IFACE-03 | Shipped | Explicit `of Interface` selects an applicable receiver method. | [tests](../../crates/memobits-cli/tests/cli_cases/extensions.rs) |
| IFACE-04 | Shipped | A direct module import activates public extensions. A selective symbol import alone does not. | [cross_module_pub_extend_activation](../../examples/guide/src/generics.mb) |
| IFACE-05 | Shipped | Generic callers select and forward interface implementations and associated types. | [generic_interface_forwarding](../../examples/guide/src/generics.mb), [nested_associated_projections](../../examples/guide/src/generics.mb) |
| IFACE-06 | Shipped | Nominal operators select Core interfaces. Primitive operators retain built-in behavior. | [user_defined_add](../../examples/guide/src/operators.mb) |
| IFACE-07 | Shipped | Type and constant parameters, method generics, explicit arguments, multiple bounds and projections. | [generic_interface_methods](../../examples/guide/src/generics.mb), [bounds_can_name_projected_associated_types](../../examples/guide/src/generics.mb) |
| IFACE-09 | Shipped | Interface method signatures resolve Self to the concrete owner alongside associated results. | [interface_self_and_associated_results](../../examples/guide/src/generics.mb) |
| IFACE-08 | Shipped | Arithmetic, bitwise, shift, comparison, negation and compound assignment interfaces. | [generic_compound_assignments](../../examples/guide/src/operators.mb), [tests](../../crates/memobits-cli/tests/cli_cases/operators.rs) |

## Ownership, references and heap storage

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| OWN-01 | Shipped | Primitive copies, whole-owner moves and path-sensitive availability checks. | [owned_string_names_move_into_fields](../../examples/guide/src/ownership.mb), [tests](../../crates/memobits-cli/tests/cli_cases/ownership.rs) |
| OWN-02 | Partial | Explicit copies for supported copyable values. No general aggregate cloning or implicit partial moves. | [key_map_reads_copyable_values](../../examples/guide/src/collections.mb) |
| OWN-03 | Shipped | `borrow` gives read-only access and `share` gives exclusive access. Calls use explicit conversions where required. | [access_modes_and_owners](../../examples/guide/src/functions.mb) |
| OWN-04 | Partial | Reborrows, projections and local handles depend on the referent. Returned text views require a source. Receiver calls support fresh owned temporaries and projections with the source's access rights. | [borrow_primitive_fields_and_elements](../../examples/guide/src/ownership.mb), [returned_string_views](../../examples/guide/src/text.mb), [temporary_and_projected_core_receivers](../../examples/guide/src/core_collections.mb), [temporary_and_projected_method_receivers](../../examples/guide/src/collections.mb), [core_and_user_methods_resolve_on_temporary_and_loaned_projections](../../crates/memobits-cli/tests/temporary_receivers.rs) |
| OWN-05 | Shipped | Normal exits and replacement release admitted owners. A trap discards the instance. | [overwrite_releases_the_old_value](../../examples/guide/src/ownership.mb) |
| OWN-06 | Shipped | `drop` consumes a whole named owned `string`, `List<T>` or `Box<T>` without live loans. Mutable bindings may be initialized again. | [explicit_drop](../../examples/guide/src/ownership.mb), [explicit_drop_box_and_string_list](../../examples/guide/src/ownership.mb) |
| OWN-07 | Shipped | `swap` exchanges same-type places. Equal runtime indices in one collection do nothing. | [swap_accepts_dynamic_indices_and_noop_equal_indices](../../examples/guide/src/ownership.mb) |
| OWN-08 | Shipped | Named whole-record loans, reborrows and forwarded shares with owned fields, including replacement. | [nested_tuple_owner_transfers_and_named_record_loans_clean_up_in_one_page](../../crates/memobits-cli/tests/tuple_owned_temporaries.rs), [shared_string_field_replacement](../../examples/guide/src/aggregates.mb), [forward_string_struct_parameters](../../examples/guide/src/ownership.mb) |

## Structs, enums, patterns and outcomes

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| AGG-01 | Shipped | Struct literals with per-instance defaults, empty structs, field access, whole moves and internal calls. | [field_defaults](../../examples/guide/src/aggregates.mb), [struct_pattern_shorthand_and_empty_record](../../examples/guide/src/aggregates.mb) |
| AGG-02 | Shipped | Whole-struct destructuring recovers concrete generic arguments from owned values and checks field visibility and completeness. | [generic_patterns_transfer_owned_fields](../../examples/guide/src/generics.mb), [destructure_heap_owning_structs](../../examples/guide/src/ownership.mb) |
| AGG-03 | Shipped | Internal transfer and cleanup of mixed records, tuples, arrays, Lists and Boxes, including partial construction. | [move_and_lend_mixed_owners](../../examples/guide/src/ownership.mb), [tests](../../crates/memobits-cli/tests/owner_composition.rs), [string_struct_with_nested_heap_owner_and_list](../../examples/guide/src/aggregates.mb) |
| AGG-04 | Partial | Direct calls can borrow or share temporary records with owned strings. Stored temporary loans and indirect calls remain gated. | [borrow_string_struct](../../examples/guide/src/ownership.mb), [borrow_temporary_record_for_direct_call](../../examples/guide/src/aggregates.mb) |
| AGG-05 | Shipped | Nominal enums with contextual unit and payload variants. | [contextual_unit_variants](../../examples/guide/src/enums_outcomes.mb), [enums](../../examples/guide/src/enums_outcomes.mb) |
| PAT-01 | Shipped | Exhaustive consuming and read-only matches. Matching by loan leaves the owner usable. | [borrowed_and_consuming_match_on_list_payload_enums](../../examples/guide/src/enums_outcomes.mb) |
| PAT-02 | Shipped | Nested patterns, literals, constants, ranges, alternatives, `@` and guards. | [guards_in_string_tuples](../../examples/guide/src/enums_outcomes.mb), [tests](../../crates/memobits-cli/tests/g7_patterns.rs) |
| OUT-01 | Shipped | `T?`, `T ! E` and `T ?! E` with the last equivalent to `T? ! E`. | [outcomes](../../examples/guide/src/enums_outcomes.mb), [optional_sugar](../../examples/guide/src/enums_outcomes.mb) |
| OUT-02 | Partial | Derived errors preserve identity and supported fields. Cross-boundary payloads follow the Component and package contracts. | [derived_error_with_string_message](../../examples/guide/src/enums_outcomes.mb), [component_outcomes_preserve_derived_error_fields_and_identity](../../crates/memobits-cli/tests/cli_cases/components.rs) |
| OUT-03 | Partial | Immutable borrowed text results with explicit `from` provenance, including nested options and supported records. | [nested_returned_string_views](../../examples/guide/src/text.mb), [returned_string_view_in_record](../../examples/guide/src/text.mb) |
| OUT-04 | Shipped | Owned string successes in outcomes, including storage in aggregates and consuming matches. | [string_results_everywhere](../../examples/guide/src/enums_outcomes.mb) |

## Collections, bytes and text

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| COL-01 | Shipped | Fixed `array<T, N>`, including supported owning elements. Repetition evaluates the initializer per element. | [owned_array_elements](../../examples/guide/src/collections.mb), [tests](../../crates/memobits-cli/tests/e1_owned_elements.rs) |
| COL-02 | Shipped | Checked indexing and projected stores. Constant invalid indices are diagnosed and dynamic violations trap. | [tests](../../crates/memobits-cli/tests/cli_cases/arrays.rs) |
| COL-03 | Shipped | Core `List<T>` with primitive, aggregate and owned elements. Fixed memory uses a bounded reusable pool. | [list_element_types](../../examples/guide/src/collections.mb), [fixed_pool_reuses_released_nested_lists](../../crates/memobits-cli/tests/alloc_layer.rs) |
| COL-04 | Partial | Live element loans block invalidating mutation. `get` copies supported values. `pop`, `replace` and `swap` transfer owners. | [replace_and_swap_list_elements](../../examples/guide/src/collections.mb), [tests](../../crates/memobits-cli/tests/e1b_lists.rs) |
| COL-05 | Shipped | `contains` and `index_of` on supported primitive elements. The latter returns the first zero-based index or absence. | [tests](../../crates/memobits-cli/tests/cli_cases/lists.rs), [tests](../../crates/memobits-cli/tests/cli_cases/arrays.rs) |
| COL-06 | Shipped | Forward array and List loops copy copyable elements and lend other supported elements. | [loop_over_an_array_of_strings](../../examples/guide/src/collections.mb), [list_iteration](../../examples/guide/src/collections.mb) |
| COL-07 | Shipped | Core byte offsets, ordered visits and endian cursors for fixed byte arrays (L23). | [byte_cursor_checks_packet_boundaries](../../examples/guide/src/byte_io_examples.mb), [tests](../../crates/memobits-cli/tests/byte_io.rs) |
| COL-08 | Shipped | Checked `List` insertion and removal shift the tail and transfer owned elements. | [list_insert_and_remove_transfer_owned_elements](../../examples/guide/src/collections.mb) |
| COL-09 | Shipped | Capacity controls and fallible growth. A failed `try_push` returns the rejected owner. | [list_capacity_reserve_and_shrink](../../examples/guide/src/collections.mb), [library_collections_recover_rejected_values_in_one_page](../../crates/memobits-cli/tests/alloc_layer.rs) |
| COL-10 | Partial | Embedded Queue, IntSet, IntMap and concrete integer and string Map/Set specializations. Custom equality is available through Core EqSet and EqMap. IntMap supports scoped read and update callbacks. Core take transfers stored entries. Embedded lookup is linear. The opt-in [portable hash tables](../../crates/memobits-core/portable/README.md#hash-policies) use separate source implementations. | [core_collections_are_available_without_imports](../../examples/guide/src/core_collections.mb), [signed_integer_keys_dispatch_alongside_string_keys](../../examples/guide/src/core_collections.mb), [integer_map_scoped_owned_access](../../examples/guide/src/core_collections.mb), [integer_map_update_refusal_preserves_value](../../examples/guide/src/core_collections.mb) |
| COL-11 | Partial | Embedded KeySet and KeyMap use `KeyIdentity`. Equal `u32` IDs denote the same key. `read` lends a value, `update` lends it exclusively and `take` transfers the entry. Core also supports `EqSet` and `EqMap` via stable `KeyEquality`. | [equality_keys_compare_all_bits_and_ignore_labels](../../examples/guide/src/collections.mb), [key_map_scoped_update](../../examples/guide/src/collections.mb), [key_map_reads_values_without_removing_them](../../examples/guide/src/collections.mb), [key_map_reads_lend_values_without_removal_under_a_fixed_pool](../../crates/memobits-cli/tests/alloc_layer.rs) |
| COL-12 | Shipped | Queue, set and map `visit` methods lend entries in order and support early stop. | [collection_visits_preserve_order_after_removal_and_growth](../../examples/guide/src/core_collections.mb), [collection_visits_lend_records_once_and_release_them_on_stop](../../crates/memobits-cli/tests/alloc_layer.rs) |
| COL-13 | Shipped | List spread appends iterable sources in order. Comprehensions use a loop with a final expression. | [list_spread_keeps_sources_and_appends_in_order](../../examples/guide/src/collections.mb), [list_comprehension_projects_borrowed_elements](../../examples/guide/src/collections.mb), [early_comprehension_returns_release_partial_owners_and_nested_lists](../../crates/memobits-cli/tests/list_builders.rs) |
| COL-14 | Shipped | Portable source package with initialized slots, bounded ring, unsigned hash keys and ranked heap. Ring clear releases live owners and retains its slot count. | [tests](../../crates/memobits-cli/tests/portable.rs) |
| COL-15 | Shipped | Checked pair updates, streaming projection, fallible folds and bounded append in the portable package. | [tests](../../crates/memobits-cli/tests/portable.rs) |
| COL-16 | Shipped | Cooperative Agenda with caller-supplied time, explicit polling and cancellation. | [tests](../../crates/memobits-cli/tests/portable.rs) |
| COL-17 | Shipped | Dense portable policy tables and sets support fallible reserve, scoped visits, retention, clearing and bulk moves. | [reserve_visit_and_retain_mixed_owners](../../crates/memobits-core/portable/src/keyed.mb), [tests](../../crates/memobits-cli/tests/portable_v3.rs) |
| STR-01 | Shipped | Valid UTF-8 `string` values, escapes and raw backtick literals. Length and offsets use bytes. | [string_escapes_and_raw_strings](../../examples/guide/src/text.mb), [text_bytes](../../examples/guide/src/text.mb) |
| STR-02 | Shipped | Validate fixed byte buffers and convert a checked prefix to owned text. | [fixed_bytes](../../examples/guide/src/collections.mb), [utf8-validator](../../examples/apps/utf8-validator/README.md) |
| STR-03 | Shipped | Concatenation, capacity-reusing `push_str` and replacement. Fixed pools can run out. | [text_repeated_push_str](../../examples/guide/src/text.mb), [fixed_memory_string_heap_operations_run_without_memory_growth](../../crates/memobits-cli/tests/alloc_layer.rs) |
| STR-04 | Shipped | A `char` is one Unicode scalar. Iterating over text visits scalars. | [character_literals](../../examples/guide/src/text.mb), [text_loop](../../examples/guide/src/text.mb) |
| STR-05 | Shipped | `slice` copies a half-open byte range or returns absence on invalid boundaries. | [string_scalar_steps_and_slices](../../examples/guide/src/text.mb) |
| STR-06 | Shipped | Single-line expression interpolation with escaped braces, padding, radix and precision. | [interpolation_expressions](../../examples/guide/src/text.mb), [interpolation_alignment_radix_and_precision](../../examples/guide/src/text.mb) |
| STR-07 | Deferred | Alternative string representations require measurements and a value-semantics contract. | [optimization gates](../roadmap.md#compiler-decision-gates) |
| STR-08 | Shipped | `starts_with`, `ends_with` and `find` with UTF-8 byte offsets. | [string_prefix_and_find](../../examples/guide/src/text.mb), [string_ends_with](../../examples/guide/src/text.mb) |
| STR-09 | Shipped | `split_next` reports field boundaries and delimiter presence, retaining empty fields. | [delimiter_splitting](../../examples/guide/src/text.mb) |
| STR-10 | Partial | Borrow a checked range with `view` or validate and borrow bytes with `view_str` and `view_str_checked`. The latter writes validation status to a shared record. See OUT-03 for returned views. | [string_views](../../examples/guide/src/text.mb), [view_str_rejects_invalid_utf8](../../examples/guide/src/text.mb), [checked_byte_view_reports_and_resets_status](../../examples/guide/src/text.mb) |
| STR-11 | Shipped | Fixed byte windows support checked relative access, slicing, emptiness, search and scoped visits. | [byte_view_slices_are_relative_and_checked](../../examples/guide/src/byte_io_examples.mb), [byte_view_search_respects_range](../../examples/guide/src/byte_io_examples.mb), [test_parse_get_and_post](../../examples/apps/http11-parser/src/parser.mb) |
| STR-12 | Shipped | Portable UTF-16 and UTF-8 offset conversion at scalar boundaries. | [tests](../../crates/memobits-cli/tests/portable.rs) |
| STR-13 | Shipped | Recoverable UTF-8 append with exclusive access and unchanged text on refusal. | [try_append_utf8_text](../../examples/guide/src/text.mb), [string_push_str_rejects_aliases_and_read_only_receivers](../../crates/memobits-cli/tests/cli_cases/strings.rs) |
| STR-14 | Shipped | Full default case conversion and default or Turkic case folding in the optional Unicode source package. See the [client](../../benchmarks/unicode-client/src/main.mb). | [unicode_case_expands_and_handles_context](../../crates/memobits-core/unicode/src/unicode.mb) |
| STR-15 | Shipped | Signed i64 integer parsing and formatting for bases 2 through 36 and a byte-limited join. | [signed_radices_and_bounded_join](../../crates/memobits-core/portable/src/text.mb) |

## Modules, packages, CLI and artifacts

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| PKG-01 | Shipped | `project.toml`, source roots, entry points and explicit manifest paths. | [tests](../../crates/memobits-cli/tests/cli_cases/project.rs) |
| PKG-02 | Partial | Module imports, aliases, grouped symbols, public fields and public symbol re-exports via `pub use` (L24). | [pub_use_reexports_symbol](../../examples/guide/src/ownership.mb), [module-imports](../../examples/topics/module-imports/README.md) |
| PKG-03 | Partial | Local dependency graphs, `mb deps --why`, locks and [read-only lock comparison](package-dependencies.md#review-before-refreshing). Public source exports include interfaces such as `KeyIdentity`. Separate binary packages have a narrower surface. | [source_dependency_public_types_keep_their_package_identity](../../crates/memobits-cli/tests/cli_cases/project.rs), [key_set_uses_user_identity_projection](../../examples/guide/src/collections.mb) |
| PKG-04 | Shipped | External binary sidecars flatten nested dependencies and verify package metadata and hashes before execution. | [external_binary_sidecars_are_flattened_for_source_and_artifact_runs](../../crates/memobits-cli/tests/cli_cases/project.rs) |
| PKG-05 | Shipped | Each dependency selects `auto`, `internal` or `isolated`. The lock records the resolved model. Core and Component locators expose direct aliases. | [source_memory_is_independent_of_bundling](../../crates/memobits-cli/tests/fixed_memory_packages.rs), [memory_policy_is_checked_before_loading_files](../../crates/memobits-project/src/tests.rs) |
| TOOL-01 | Shipped | `check`, `test` and `build --tests` check test bodies. Ordinary `build` and `run` skip them. Invalid syntax can still fail parsing. | [check_and_test_fail_on_a_broken_test_but_build_and_run_ignore_tests](../../crates/memobits-cli/tests/test_command.rs) |
| TOOL-02 | Shipped | Build applications or libraries, select output paths and validate Wasm before replacing output. | [build_writes_valid_application_and_library_wasm_exports](../../crates/memobits-cli/tests/cli_cases/commands.rs) |
| TOOL-03 | Shipped | `mb fmt`, LSP formatting, diagnostics, navigation, completion, source references, document symbols, rename preparation, conservative rename, [punctuation fixes](lsp.md#punctuation-fixes) and full semantic tokens. See [limits](lsp.md#limits-and-recovery). | [lsp_document_formatting_returns_edits_and_skips_unchanged](../../crates/memobits-cli/tests/lsp.rs), [tests](../../crates/memobits-cli/tests/lsp.rs) |
| TOOL-04 | Shipped | CLI profile `write_str` writes UTF-8 text without adding a newline. | [repl](../../examples/apps/repl/README.md) |
| TOOL-05 | Shipped | Diagnostics for parameter modes, access and invalid outcomes. | [tests](../../crates/memobits-cli/tests/loan_diagnostics_cli.rs), [tests](../../crates/memobits-cli/tests/cli_cases/outcomes.rs) |
| TOOL-06 | Shipped | Formatting reaches a stable result checked by `mb fmt --check`. | [tests](../../crates/memobits-cli/tests/s5_fmt.rs) |
| TOOL-07 | Shipped | Sample session blocks exercise interactive examples with recorded input and output. | [sample_session_examples_match_documented_output](../../crates/memobits-cli/tests/examples_documented.rs) |
| TOOL-08 | Shipped | CLI input includes owned `read_line` and buffer-based `read_line_into`. | [tests](../../crates/memobits-cli/tests/host_text_io_cli.rs) |
| TOOL-09 | Partial | [Source inspection](../development/inspection.md) supports line breakpoints, stepping, Linux thread CPU, memory growth and reachable test line coverage for import-free Wasmi workloads. | [debug_break_step_and_continue_one_execution](../../crates/memobits-cli/tests/inspect.rs), [coverage_includes_missed_branch_and_keeps_failures](../../crates/memobits-cli/tests/inspect.rs) |

## Compiler, runtime and ABI

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| ENG-01 | Shipped | Parse, resolve, check, lower, verify ownership and generate validated Wasm for supported programs. | [every_example_project_documents_and_matches_its_output](../../crates/memobits-cli/tests/examples_documented.rs) |
| ENG-02 | Shipped | Stack frames, static data and guest heap share one linear memory with checked limits. | [tests](../../crates/memobits-cli/tests/cli_cases/memory.rs) |
| ENG-03 | Shipped | `allocator = "fixed"` fixes linear memory. Lists, boxes, owned closures and string operations can reuse the pool. Infallible allocation traps on exhaustion. | [fixed_pool_exhaustion_traps_and_more_pages_allow_the_same_request](../../crates/memobits-cli/tests/alloc_layer.rs), [core_box_works_in_fixed_memory_and_legacy_imports_still_work](../../crates/memobits-cli/tests/alloc_layer.rs), [fixed_heap_counts_constant_capacities_forwarded_by_direct_calls](../../crates/memobits-cli/tests/alloc_layer.rs) |
| ENG-04 | Shipped | Wasmi for source, tests and Core. Wasmtime for Components and explicit selection. Execution supports fuel limits. | [tests](../../crates/memobits-cli/tests/cli_cases/engines.rs), [tests](../../crates/memobits-cli/tests/trap_reports_cli.rs) |
| ENG-05 | Shipped | Diagnostics identify source spans and controlled traps include execution context where available. | [tests](../../crates/memobits-cli/tests/trap_reports_cli.rs) |
| ENG-06 | Partial | Live compiler sessions reuse checked revisions. CLI builds can opt into local disk caching with `--cache-dir DIR`. No shared remote cache is implied. | [incremental_revisions_preserve_diagnostics_and_invalidate_artifacts](../../crates/memobits-compiler/tests/snapshot.rs), [persistent_bodies_match_cold_output_across_processes](../../crates/memobits-cli/tests/cache_tests.rs) |
| ENG-07 | Shipped | Opt-in scalar optimizations verify IR, ownership and export stability. See [pass boundaries](../roadmap.md#compiler-decision-gates). | [tests](../../crates/memobits-compiler/tests/pipeline.rs), [tests](../../crates/memobits-cli/tests/optimization.rs) |
| PORTABLE-01 | Shipped | Bundled source algorithms, text, JSON tokens and consuming outcome helpers. | [portable package](../../crates/memobits-core/portable/README.md), [collection report](../../examples/apps/collection-report/README.md) |
| PORTABLE-02 | Shipped | Bounded JSON events across chunks, [key selection and validated skipping](../development/json-stream.md#selecting-object-members), checked output with retries and complete document validation. | [Stream report](../../examples/apps/stream-report/README.md), [tests](../../crates/memobits-cli/tests/portable_v3.rs) |
| PORTABLE-03 | Shipped | Binary buffer and cursor for endian integers, canonical varints, ZigZag, byte ranges and length-prefixed UTF-8. | [Cargo index](../../examples/apps/cargo-index/README.md), [tests](../../crates/memobits-cli/tests/portable_v3.rs) |
| PORTABLE-04 | Shipped | Typed error context with an inline origin, lazy missing-value conversion and failure recovery. | [frame_order_and_lazy_recovery](../../crates/memobits-core/portable/src/outcomes.mb) |
| PORTABLE-05 | Shipped | Two-dimensional vectors, matrices, segment projection, [closed bounds](../development/math-time.md#geometry-and-measurements) and mergeable running statistics. | [matrix_order_and_inverse](../../crates/memobits-core/portable/src/linear.mb), [streaming_statistics_merge_and_empty_policy](../../crates/memobits-core/portable/src/linear.mb) |
| PORTABLE-06 | Shipped | Checked durations, signed Unix millisecond arithmetic and strict UTC text. | [era_boundaries_keep_the_epoch_and_weekday](../../crates/memobits-core/portable/src/calendar.mb), [utc_millisecond_boundaries](../../crates/memobits-core/portable/src/calendar.mb) |
| PORTABLE-07 | Shipped | Portable binary64 trigonometry, two-argument angle, length, exponential, natural logarithm and power. | [navigation_round_trip](../../benchmarks/development/numerics/navigation/src/main.mb), [power_precision_and_extremes](../../crates/memobits-core/portable/src/exponential.mb) |
| PORTABLE-08 | Shipped | Compensated sums, dot products, projection and two-variable solve. | [compensated_products_recover_cancellation](../../crates/memobits-core/portable/src/summation.mb), [near_parallel_rows_and_perpendicular_projection](../../crates/memobits-core/portable/src/linear.mb) |
| PORTABLE-09 | Shipped | Checked fixed decimals with explicit scaling, exact or half-even rounding and text conversion. | [invoice_rounds_after_multiplication](../../benchmarks/development/numerics/invoice/src/main.mb), [fixed_decimal_bounds](../../crates/memobits-core/portable/src/fixed.mb) |
| PORTABLE-10 | Shipped | Directly rounded decimal to binary32 or binary64 conversion and unsigned radices. | [parsing_rounds_once_at_the_target_width](../../crates/memobits-core/portable/src/floating.mb), [unsigned_text_round_trip](../../crates/memobits-core/portable/src/scan.mb) |
| EMBED-01 | Shipped | Package-root literal files, immutable binary queries, checked range transfers and validated UTF-8 text. | [embedded_resources_are_static_and_byte_indexed](../../examples/guide/src/byte_io_examples.mb), [tests](../../crates/memobits-cli/tests/embedded_resources.rs) |
| HOST-01 | Partial | Native streams, terminal checks, raw byte I/O and optional guest exit status. Both formats support the CLI console table. | [tests](../../crates/memobits-cli/tests/host_capability_cli.rs), [host-capability](../../examples/topics/host-capability/README.md) |
| HOST-02 | Shipped | Selected targets, `host::cli::io` imports and startup grants with optional denial. | [tests](../../crates/memobits-cli/tests/host_selection.rs), [example](../../examples/topics/optional-console/README.md) |
| HOST-03 | Shipped | Header, verified JSON locator and runtime-only execution. | [tests](../../crates/memobits-runner/tests/standalone.rs) |
| HOST-04 | Shipped | Native CLI arguments, named environment values and an explicit working directory alias. | [tests](../../crates/memobits-cli/tests/process_inputs.rs), [environment_requires_named_access](../../examples/guide/src/host_services.mb) |
| HOST-05 | Shipped | Named read snapshots and explicit grants for creation, deletion, moves and renames. | [tests](../../crates/memobits-cli/tests/host_selection.rs), [tests](../../crates/memobits-cli/tests/file_grants.rs), [file_creation_never_accepts_a_guest_path](../../examples/guide/src/host_services.mb) |
| HOST-06 | Shipped | Independent native clocks and randomness with scripted test providers. | [tests](../../crates/memobits-cli/tests/sample_grants.rs), [elapsed_time_does_not_decrease](../../examples/guide/src/host_services.mb) |
| HOST-07 | Shipped | Native custom scalar imports and launch-scoped Rust callbacks. | [tests](../../crates/memobits-cli/tests/custom_host.rs), [custom_calls_need_an_embedding_application](../../examples/guide/src/host_services.mb) |
| HOST-08 | Shipped | Embedded HTTP GET handles, explicit destination grants and cancellation. | [tests](../../crates/memobits-cli/tests/http_host.rs), [http_requires_an_explicit_destination](../../examples/guide/src/host_services.mb) |
| HOST-09 | Shipped | Versioned WIT imports for scalars, text, byte buffers and registered callbacks with strict version checks. | [tests](../../crates/memobits-cli/tests/wit_hosts.rs), [scalar_flush_uses_the_console_grant](../../examples/guide/src/host_services.mb) |
| HOST-10 | Partial | Trusted synchronous SDK and separate one-shot Worker with timeout, cancellation and byte/page budgets. | [embedded image](../../examples/apps/embedded-image/README.md), [Web SDK](../../crates/memobits-runner/web/README.md), [acceptance](../compiler/embedded-hosts.md) |
| HOST-11 | Partial | Persistent browser UI, bounded drawing, network reads and scoped storage through typed custom callbacks. | [browser applications](../compiler/browser-applications.md), [Chromium tests](../../crates/memobits-runner/web/verify-web-services.cjs), [custom_calls_need_an_embedding_application](../../examples/guide/src/host_services.mb) |
| HOST-12 | Partial | Generated application shell, scoped interactive Worker, browser UI, bounded streams, storage, graphics, policy-selected shaders, compute, media and offline support. | [Web platform](../../crates/memobits-runner/web/platform/README.md), [Chromium verification](../../crates/memobits-runner/web/platform/README.md#chromium-verification), [custom_calls_need_an_embedding_application](../../examples/guide/src/host_services.mb) |
| HOST-13 | Partial | Persistent Core event sessions on Wasmi and Wasmtime with scoped timers, file, process, loopback, HTTP and SQLite commands. | [event_turns_retain_globals_reset_fuel_and_stop_on_failure](../../crates/memobits-runtime/src/tests.rs), [tests](../../crates/memobits-runner/tests/platform.rs), [applications](../../crates/memobits-runner/platform/README.md) |
| HOST-14 | Partial | Browser budgets, authenticated routes, scoped markup, OPFS, GPU uploads, media, parallel jobs, background events and permission-dependent devices. | [custom_calls_need_an_embedding_application](../../examples/guide/src/host_services.mb), [Chromium checks](../../crates/memobits-runner/web/platform/advanced.md), [device diagnostics](../../crates/memobits-runner/web/platform/advanced-hardware/README.md) |
| ABI-01 | Partial | Experimental package interface for supported values, nested public record lists, ownership transfer and borrowed text results. | [binary_package_list_boundary_deep_copies_and_cleans_owned_values](../../crates/memobits-cli/tests/cli_cases/project.rs), [binary_package_nested_borrowed_string_options_keep_the_callers_source_alive](../../crates/memobits-cli/tests/cli_cases/project.rs) |
| ABI-02 | Partial | Entry adapters handle owned UTF-8, bounded aggregates, scalar options through 32 levels and supported outcomes. | [component_nested_scalar_options_support_thirty_two_levels_and_reject_thirty_three](../../crates/memobits-cli/tests/cli_cases/components.rs) |
| ABI-03 | Partial | Default builds publish Components with decoded WIT and JSON. The documented imports and exports include supported derived errors. No stable external ABI. | [component_outcomes_preserve_derived_error_fields_and_identity](../../crates/memobits-cli/tests/cli_cases/components.rs), [component](../../examples/topics/component/README.md) |
| ABI-04 | Partial | Isolated Component package links copy owned values and reject reference parameters and borrowed results. | [component_copies_strings_across_nested_isolated_packages](../../crates/memobits-cli/tests/fixed_memory_packages.rs), [component_rejects_reference_imports_before_publication](../../crates/memobits-cli/tests/fixed_memory_packages.rs) |
| ABI-05 | Shipped | Trusted Core sessions keep opaque, instance-local owners with private collections. | [persistent_totals](../../benchmarks/port-session/src/main.mb), [host checks](../../crates/memobits-runner/web/port-session-test.mjs) |

## Consumers and verification

| ID | Status | Supported scope | Evidence |
| --- | --- | --- | --- |
| USE-01 | Shipped | The executable language guide checks behavior with assertions and runs as a small standalone program. | [guide](../../examples/guide/README.md) |
| USE-02 | Shipped | Bounded grid pathfinding with reachable and unreachable cases. | [astar](../../examples/apps/astar/README.md) |
| USE-03 | Partial | ASCII decimal lexer with spans and errors. A complete ENF parser is outside the example. | [enf-lexer](../../examples/apps/enf-lexer/README.md) |
| USE-04 | Shipped | FNV-1a, DJB2 and Adler-32 over byte arrays. | [checksums](../../examples/cryptography/apps/checksum/README.md) |
| USE-05 | Shipped | Example output and test summaries are compared with actual CLI results. | [every_example_project_documents_and_matches_its_output](../../crates/memobits-cli/tests/examples_documented.rs) |

See the [Core capability review](core-capability-review.md) for the current data-processing surface and reference comparisons.

## Asynchronous tasks

[Owned tasks](rules.md#owned-asynchronous-tasks) support private
`async fn` bodies with default u32 pairs or [typed requests and children](rules.md#typed-requests-and-child-tasks) via `using(Query, Reply)` and `let n: u32 = await task child(2);`. Use `poll(None)`,
`poll(Some((ticket, reply)))` and consuming `cancel()`. The caller schedules
the next turn. [Structured tasks](rules.md#cooperative-control-flow)
can await inside conditions and loops. Resume `Yielded` with `poll(None)`.
Use `(await key)` in eager operands, `loop x in values` over an immutable
owned primitive List, and `return await task countdown(n - 1);` for a
self tail call. Before a later await, a direct call to a non-generic function
in the same module can save an explicitly declared primitive result.
For other calls, bind the result first or use a supported numeric cast.
A numeric local's compound update reads its old value before the request.
See [the suspended update](../../examples/guide/src/functions.mb). See [ordered_reads, survey, local_walk and countdown](../../examples/guide/src/functions.mb).
