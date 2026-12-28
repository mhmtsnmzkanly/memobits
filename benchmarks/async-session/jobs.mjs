// One trusted application, one active task and at most one timer per task.
// IDs never wrap. A reply carries the external ID, never a guest ticket.
export async function exercise(openStateSession, bytes) {
    function check(value, message) {
        if (!value) throw Error(message);
    }
    const timers = new Map();
    let generation = 0;
    let sequence = 0;
    let peakTimers = 0;
    let peakSessions = 0;
    let sessions = 0;
    let reference;

    async function start(kind) {
        const app = await openStateSession(bytes, {dispose: "cancel_" + kind});
        app.start(kind);
        const owner = ++generation;
        peakSessions = Math.max(peakSessions, ++sessions);
        const pages = app.stats().pages;
        const trace = [];
        let pending;
        let retired = false;
        let polls = 0;
        let yields = 0;

        function dispatch(ticket, delay) {
            check(Number.isSafeInteger(++sequence), "exhausted request IDs");
            const id = sequence;
            let handle;
            const fired = new Promise(resolve => {
                handle = setTimeout(() => {
                    timers.delete(id);
                    resolve(id);
                }, delay);
            });
            timers.set(id, handle);
            peakTimers = Math.max(peakTimers, timers.size);
            return {owner, ticket, id, delay, fired};
        }

        // Only tests inject mismatched tickets directly into the guest.
        async function poll(ticket = 0, reply = 0) {
            const initial = app.stats();
            for (;;) {
                const value = app.update("poll_" + kind, ticket, reply);
                polls++;
                if (value === 1) {
                    check(++yields <= 32, "yield budget");
                    await new Promise(resolve => setTimeout(resolve, 0));
                    ticket = reply = 0;
                    continue;
                }
                if (value >= 100 && value < 200) {
                    const stage = Math.floor((value - 100) / 10);
                    const delay = value % 10;
                    if (pending) {
                        check(kind === "line" && stage === pending.ticket &&
                            delay === pending.delay, "changed repeated request");
                    } else {
                        pending = dispatch(stage, delay);
                        trace.push(value);
                    }
                } else if (value >= 20 && value < 30) {
                    check(kind === "tree" && pending?.ticket === value - 20, "wrong wait");
                } else {
                    check(!pending, "lost request");
                    trace.push(value);
                }
                const current = app.stats();
                check(current.pages === pages && current.bytesRead === initial.bytesRead &&
                    current.bytesWritten === initial.bytesWritten, "unexpected growth or copy");
                return value;
            }
        }

        function deliver(id, reply) {
            if (retired || pending?.owner !== owner || pending.id !== id) return false;
            const {ticket} = pending;
            pending = undefined;
            return poll(ticket, reply);
        }

        function cancelGuest() {
            if (retired) return;
            retired = true;
            app.close();
            sessions--;
        }

        return {poll, deliver, cancelGuest, trace, app,
            request: () => pending,
            counts: () => ({polls, yields, pages}),
            close() {
                if (pending) cancelTimer(pending.id);
                cancelGuest();
            }};
    }

    function cancelTimer(id) {
        clearTimeout(timers.get(id));
        timers.delete(id);
    }

    async function finish(kind, stale) {
        const job = await start(kind);
        try {
            if (kind === "tree") reference = [...job.app.query("reference")];
            const before = sequence;
            check(await job.poll() === 112, "start");
            check((job.counts().yields > 0) === (kind === "tree"), "child yield");
            const first = job.request();
            check(job.deliver(stale, 99) === false, "previous generation");
            check(job.deliver(first.id + 1, 99) === false, "future reply");
            check(await job.poll() === (kind === "tree" ? 21 : 112), "empty poll");
            check(await job.poll(2, 99) === (kind === "tree" ? 21 : 112), "future ticket");
            check(await job.deliver(await first.fired, 2) === 122, "first reply");
            check(job.deliver(first.id, 99) === false, "duplicate callback");
            check(await job.poll(1, 99) === (kind === "tree" ? 22 : 122), "old ticket");
            check(await job.deliver(await job.request().fired, 2) === 134, "second reply");
            const last = await job.request().fired;
            check(await job.deliver(last, 38) === 1042, "result");
            check(job.deliver(last, 38) === false && await job.poll() === 0, "closed");
            check(sequence - before === 3, "duplicate dispatch");
            check(String(job.trace) === String(reference), "reference mismatch");
            return job.counts();
        } finally { job.close(); }
    }

    const cancelled = await start("tree");
    await cancelled.poll();
    const stale = cancelled.request().id;
    cancelled.cancelGuest();
    check(timers.has(stale), "guest cancellation affected host work");
    cancelTimer(stale);
    check(cancelled.deliver(stale, 99) === false, "retired task");

    const tree = await finish("tree", stale);
    const line = await finish("line", stale);
    for (const mode of ["drop", "close", "exhaust"]) {
        const job = await start("tree");
        try {
            await job.poll();
            const request = job.request();
            if (mode === "drop") {
                await request.fired;
                check(await job.poll() === 21, "dropped reply");
            }
            if (mode === "exhaust") {
                let trapped = false;
                try { job.app.update("exhaust"); }
                catch (error) { trapped = error instanceof WebAssembly.RuntimeError; }
                check(trapped, "expected allocation failure");
                let closed = false;
                try { job.app.update("poll_tree", 1, 2); }
                catch (error) { closed = /closed/.test(error.message); }
                check(closed, "trapped session usable");
            }
        } finally {
            job.close();
            job.close();
        }
        check(!timers.size && !sessions, "leaked work");
    }
    check(peakSessions === 1 && peakTimers === 1, "overlapping work");
    return {tree, line, reference, peakSessions, peakTimers};
}
