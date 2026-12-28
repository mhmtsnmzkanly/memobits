# Project a pointer packet into a viewport

The [program](src/main.mb) reads one JSON object using a depth limit of
four containers and a decoded token limit of 32 bytes. The caller supplies
two field names. Each must occur exactly once after escape decoding and
hold a signed 32-bit integer. Unknown fields may contain nested arrays or
objects. The reader validates those values without retaining them.
A malformed suffix rejects the complete packet.

The program clips the position (42, −7) to a closed rectangle with corners
(0, 0) and (640, 480). It verifies the new y coordinate and returns the
x coordinate, 42. It uses a fixed one-page heap and no host capabilities.

Run from the repository root with a current CLI on PATH.

```sh
project=benchmarks/development/projection/project.toml
mb test --project "$project"
mb run --project "$project"
work=$(mktemp -d)
mb build --project "$project" --core --output "$work/point.wasm"
mb run "$work/point.wasm"
```

The two tests cover field requirements, duplicate decoded keys, invalid
numbers, excessive depth, invalid skipped values and trailing data. Both
runs should print `Result: i32(42)`.
