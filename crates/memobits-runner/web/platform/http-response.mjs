// Release an unsuccessful response body before reporting the host failure.
export async function ensureResponseOk(response, error = 3) {
    if (response.ok) return;
    try {
        await response.body?.cancel();
    } catch {
        // The request may already have been aborted or its body closed.
    }
    throw error;
}
