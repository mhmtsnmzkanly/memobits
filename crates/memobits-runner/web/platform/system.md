# Browser system services

Import `system` alongside `wire`. The page grants capabilities explicitly.
No clipboard or notification permission is requested during startup.

| Grant | Operations | Events |
| --- | --- | --- |
| timer | timer(id, ms, repeat), cancel(id), frame(id) | 50 timer, 51 animation frame |
| clipboard | clipboard_read(request), clipboard_write(request, text) | 52 result |
| notifications | notification_permission(request), notify(id, title), dismiss(id) | 53 permission, 54 click/error |
| routing | navigate(route), subscribe_route() | 55 route |
| state | state_set(key, text), state_set_event(key), state_get(request, key), bind(key, node), unbind(key, node), state_delete(key) | 56 value |
| components | component(id, parent, text), component_text(id, text), component_release(id) | none |

Events carry the request or resource ID, status and optional text. Status
0 indicates success, 1 denial, 2 invalid input, 3 failure, 4 quota exceeded,
5 missing state. Command errors arrive as event 3. Browser clipboard and
notification availability depends on secure context, user activation,
permissions and browser support. Permission prompts require an explicit
application command, host policy `allowNotificationPrompt: true` and active
user activation. Run `xvfb-run -a node notifications.cjs PLATFORM_DIST` for native
notification permission, creation and cleanup in headed Chromium.

Routing requires a policy such as `routing: {scope: 'myapp', routes: [0,1]}`.
Navigation uses a scoped fragment in the current document. Back and forward
within the scope emit route events. Call subscribe_route to receive the
initial deep link and subsequent history changes. State is session-local to the broker and
is cleared on close. Binding additionally requires the ui grant and accepts
text, button, input, textarea or component headers. Components are
bounded containers with a dedicated text header. Child handles survive
header updates and are released with the component. Browser resources are released on close.

There are at most 64 timers, 16 notifications, 16 pending permission/clipboard
operations, 128 state keys and 256 bindings. Timer intervals range from
10 ms to 24 hours. Text values are limited to 4096 UTF-8 bytes.
