# Playhouse Test Range

A compact technical scene for exercising the shared game host. Start the
scene, move with the arrow keys, and press E to finish. Restart, pause,
save and load through the sidebar. The run ends after 600 ticks.

```sh
mb test --project examples/games/game-lab/project.toml
python3 examples/libraries/mb-game/tools/build.py --bin target/debug examples/games/game-lab /tmp/game-lab-site
python3 -m http.server 8080 --bind 127.0.0.1 --directory /tmp/game-lab-site
```

The browser suite in [the shared tests](../../libraries/mb-game/tests/README.md)
also stages the scene with the WebGL renderer and matching grant. Seed 42
selects its perspective camera and seed 41 selects the isometric camera.
Starting accepts other seeds, but restoration accepts only 41 and 42. Use
41 with the iso renderer and 42 with the gl renderer for save/load tests.
Use distinct game IDs when changing renderer under the same origin.

Open http://127.0.0.1:8080/ while the local server is running.
