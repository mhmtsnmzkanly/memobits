# markdown

Markdown to HTML converter with block and inline ASTs, HTML escaping, AST transforms, and strict error reporting.

Modules:
- `src/types.mb`: `Inline` recursive AST (`Box<List<Inline>>`), `Block` AST (`Heading`, `Paragraph`, `CodeBlock`, `BlockQuote`, `BulletList`, `OrderedList`, `ThematicBreak`), `RenderOptions`, `DocStats`, and `MdError: Error`.
- `src/text.mb`: `const` escapable punctuation table, UTF-8 scalar inspection (`char as u32`, `loop ch in s`), HTML character escaping, CRLF/LF line splitting, and prefix integer parsing.
- `src/inline.mb`: inline parser and renderer (`*`/`_` emphasis, `**`/`__` strong, `***` bold+italic, `~~` strikethrough, `` ` `` / ``` `` ``` code spans, `[label](url)` links, `![alt](url)` images, backslash escapes) plus closure walker `count_inlines_where`.
- `src/block.mb`: block parser with `T ?! MdError` strict heading depth validation (`parse_heading_strict`), fenced code blocks, blockquotes, ordered/unordered lists, thematic breaks, `List::insert`/`List::remove` transforms, and closure counter `count_blocks_where`.
- `src/html.mb`: HTML fragment and full-document renderer (`render_blocks`, `convert_markdown`) with recursive blockquote rendering and `collect_stats`.
- `src/main.mb`: runs a showcase conversion, prints stats and HTML via `write_str`, demonstrates `List::insert`/`remove` AST edits, and runs a strict-mode error tour.

Features exercised: recursive `Box<List<Inline>>`, `List::insert`/`remove`, `T ?! E`, `T ! E` with derived `Error`, `is_some`/`is_none`/`is_ok`/`is_err`, closures (`borrow fn(...) -> bool`), `const` arrays, `char as u32`, numeric suffixes (`0u32`, `96u8`), `replace`, and `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/markdown/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/markdown/project.toml
cargo run -p memobits-cli -- run examples/apps/markdown/target/cli/markdown.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/markdown/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 16 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
=== Stats ===
blocks=8 headings=2 paragraphs=1 lists=2 quotes=1 code=1 rules=1 links=1
=== HTML ===
<h1>Memobits Markdown</h1>
<p>Convert <strong>bold</strong>, <em>italic</em>, <strong><em>both</em></strong>, <del>old</del>, and <code>code</code> spans. Visit <a href="https://example.org/docs?v=1&amp;lang=mb">the guide</a> or <img src="logo.svg" alt="logo" />.</p>
<h2>Features</h2>
<ul>
  <li>ATX headings &amp; thematic breaks</li>
  <li>Ordered &amp; unordered lists</li>
  <li>Escaped punctuation: *literal* and snake_case_id</li>
</ul>
<ol>
  <li>Parse blocks</li>
  <li>Parse inline AST</li>
  <li>Render escaped HTML</li>
</ol>
<blockquote>
<p>Note: <code>&lt;script&gt;</code> tags in text &amp; code are escaped.</p>
</blockquote>
<pre><code class="language-rust">fn greet() { println!(&quot;hi &amp; bye&quot;); }
</code></pre>
<hr />
=== AST Transform ===
before=3 inserted_h1=true removed_rules=1 after=3
=== Strict Error Tour ===
  empty: [EmptyInput] line 1
  heading_depth: [InvalidHeadingLevel] line 1
  unclosed_fence: [UnterminatedCodeFence] line 3
Result: Ok(i32(0))
```
