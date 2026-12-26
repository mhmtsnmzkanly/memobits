const {webcrypto} = require("node:crypto");
globalThis.crypto ??= webcrypto;
import("./contract-test.mjs").then(({contractTest}) => contractTest())
    .then(count => console.log(`${count} web host contract checks passed`))
    .catch(error => { console.error(error); process.exitCode = 1; });
