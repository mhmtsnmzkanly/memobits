// Identical insertion and removal counts. Dense removal deliberately uses
// the last live index. Only FIFO implementations promise queue ordering.
export function collection(kind, n, type) {
    const value = type === "string" ? '"row-{i}"' : "i";
    const verify = type === "string"
        ? 'let wanted := "row-{i}"; assert(portable::equal(item.borrow(), wanted.borrow()));'
        : 'assert(item == i);';
    const create = (name, make) => `
        let made: ${name}? = portable::${make};
        var data := try made else { return -1; };`;
    const cases = {
        queue: [`var data: Queue<${type}> = Queue::with_capacity(n);`,
            "try_enqueue(value)", "dequeue()"],
        ring: [create(`RingQueue<${type}>`, "ring_queue(n)"), "try_enqueue(value)", "dequeue()"],
        dense: [create(`DenseSlots<${type}>`, "dense_slots(n)"), "try_push(value)", "take(i)"],
        sparse: [create(`SparseSlots<${type}>`, "sparse_slots(n * 8)"), "put(i * 8, value)", "take(i * 8)"],
        linear: [`var data: IntMap<${type}> = IntMap::new(); assert(data.try_reserve(n));`,
            "try_put(i, value)", ""],
        hash: [create(`Table<u32, ${type}, U32Policy>`, "table(n, U32Policy {})"),
            "try_insert(key, value)", "take(key.borrow())"],
    };
    const [init, insert, remove] = cases[kind === "collision" ? "hash" : kind];
    const key = kind === "collision" ? "i * n" : "i";
    const check = kind === "linear"
        ? `assert(data.read(i, fn(item) => ${type === "string"
            ? 'portable::equal(item, "row-{i}".borrow())' : "item.copy() == i"}) ?? false);
           assert(data.remove(i));`
        : `let ${kind === "hash" || kind === "collision" ? "(stored, item)" : "item"} :=
               try data.${remove} else { return -2; };
           ${verify}`;
    return `use portable;
use portable::{RingQueue, DenseSlots, SparseSlots, Table, U32Policy};
fn main() -> i32 {
    let n := ${n}u32;
    ${init}
    loop turn in 0..4u32 {
        loop i in 0..n {
            let key := ${key};
            let value := ${value};
            assert(data.${insert}.is_none());
        }
        assert(data.len() == n);
        loop j in 0..n {
            let i := ${kind === "dense" ? "n - 1 - j" : "j"};
            let key := ${key};
            ${check}
        }
        assert(data.len() == 0);
    }
    42
}`;
}
