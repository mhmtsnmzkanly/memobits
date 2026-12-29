# Wasm interpolation helpers

After reachability selection, the encoder scans every interpolation in the
selected functions. A text or Boolean value uses inline instructions. An
integer selects the length and write pair, a character selects the UTF-8
writer, and either float width selects the shared decimal conversion routines
and scratch storage. Only widths above the minimum byte length select the fill loop unless the numeric
writer handles right-aligned zero padding internally.

The encoder records each selected group’s first function index as it declares
the group. The body cache hashes these optional indices individually because
a character writer and a fill loop can occupy the same slot in successive
builds. Thunks and recursive cleanup functions follow the selected groups.

Heap users share the release and reservation pair. Concatenation, owned
slicing and UTF-8 validation that constructs a string also select the range
copier. A list-only program omits it. The cache records each heap helper’s
index. ABI exports, entry adapters and recursive cleanup use the same
explicit release and reservation indices as instruction emission.

Run `cargo test -p memobits-wasm heap_copy_is_selected_only_for_owned_range_copies`
to check range copy selection and execution.

Run `cargo test -p memobits-wasm interpolation_selects_only_required_helpers`
and `cargo test -p memobits-wasm cached_owner_cleanup_tracks_float_formatter_indices`
to check emitted counts, execution and cached builds.
