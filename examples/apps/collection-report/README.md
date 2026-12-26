# Collection report

This application filters sensor readings, sorts them by temperature and prints
the hot readings. Equal temperatures retain submission order. The readings own
their sensor names, so the algorithms borrow records for comparisons and move
them when filtering or sorting.

From the repository root

```sh
mb run --project examples/apps/collection-report/project.toml --allow console
mb test --project examples/apps/collection-report/project.toml --allow console
```

The output lists north at 28, east at 28 and west at 35. The application imports
the [portable source package](../../../crates/memobits-core/portable/README.md)
through its [manifest](project.toml). Tests also exercise search and aggregation
on the same readings.

## Expected output

```text
north: 28
east: 28
west: 35
Result: Ok(i32(0))
```

## Tests

The tests also round-trip JSON labels and exercise owned error payloads.

```text
test result: ok. 7 passed; 0 failed; 0 filtered out
```
