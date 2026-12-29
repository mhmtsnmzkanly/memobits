# Playhouse Test Range

A compact technical scene for exercising the shared game host. Start the
scene, move with the arrow keys, and press E to finish. Restart, pause,
save and load through the sidebar. The run ends after 600 ticks.

```sh
mb test --project applications/game-lab/project.toml
python3 libraries/mb-game/tools/build.py --bin target/debug applications/game-lab /tmp/game-lab-site
mb serve /tmp/game-lab-site --port 8080
```

The browser suite in [the shared tests](../../libraries/mb-game/tests/README.md)
also stages the scene with the WebGL renderer and matching grant. Seed 42
selects its perspective camera and seed 41 selects the isometric camera.
