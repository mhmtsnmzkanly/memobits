# Meadow Workshop art pack

This original low-poly pack is shared by the trusted game renderers. All geometry,
colors and the isometric atlas are generated locally from `generate.py`.
Python 3's standard library is sufficient. No external assets are required.

## Reproduce and verify

From the repository root, run

```sh
python3 examples/libraries/mb-game/art/generate.py
python3 examples/libraries/mb-game/art/generate.py --check
```

To generate a separate copy for comparison, use
`python3 examples/libraries/mb-game/art/generate.py --output /tmp/meadow-art`.
The generator also checks the output. The check validates mesh bounds, finite
values, unit normals, triangle winding, index ranges, size limits, PNG dimensions
and PNG checksums.

## Files and conventions

- `assets/models.json` contains version 1 and 20 indexed triangle meshes.
  Each vertex has eight numbers in the order position XYZ, flat normal XYZ,
  and palette UV. Y is up. Faces wind counterclockwise when viewed from outside.
  Each mesh is centered in the unit cube, with each axis spanning -1 to 1.
  Scale it by the object's half-extents and transform normals by the inverse
  transpose of the model transform.
- `assets/palette.png` is a 256 by 1 RGBA texture. Use nearest filtering and
  sample at the supplied texel-center UV. Unused entries are opaque black.
- `assets/atlas.png` is a transparent 960 by 768 image. Each 192 by 192 cell
  contains the corresponding model, in ID order from left to right and top to
  bottom. The software rasterizer uses orthographic projection, back-face
  culling, per-pixel depth testing, directional lighting and 2x supersampling.
  It renders the packed mesh at its authored proportions. The WebGL renderer
  may use different object half-extents and lighting.
- IDs 1–20 are explorer, neighbor, orchard tree, golden fruit, market stall,
  festival banner, raised meadow, provisions crate, garden fountain, cottage,
  meadow tile, flower shrub, river rock, path tile, picket fence, sand tile,
  water tile, footbridge, lantern, and windmill.

The mesh pack has fewer than 65,535 vertices per mesh and is below the
6 MiB decoded JSON limit. The generator uses fixed geometry and no random
numbers. Keep generated files and the generator together when changing art.
