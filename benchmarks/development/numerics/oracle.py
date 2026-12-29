"""Independent binary64 reference using the Linux libmpfr.so.6 ABI."""

import ctypes as c
import math
import struct
import threading


class _Number(c.Structure):
    _fields_ = [
        ("precision", c.c_long),
        ("sign", c.c_int),
        ("exponent", c.c_long),
        ("limbs", c.POINTER(c.c_ulong)),
    ]


_lib = c.CDLL("libmpfr.so.6")
_ptr = c.POINTER(_Number)
_lock = threading.Lock()
_NEAREST = 0


def _bind(name, result, *args):
    fn = getattr(_lib, "mpfr_" + name)
    fn.restype = result
    fn.argtypes = args
    return fn


_version = _bind("get_version", c.c_char_p)
_init = _bind("init2", None, _ptr, c.c_long)
_clear = _bind("clear", None, _ptr)
_set = _bind("set_d", c.c_int, _ptr, c.c_double, c.c_int)
_get = _bind("get_d", c.c_double, _ptr, c.c_int)
_subnormalize = _bind("subnormalize", c.c_int, _ptr, c.c_int, c.c_int)
_emin = _bind("get_emin", c.c_long)
_emax = _bind("get_emax", c.c_long)
_set_min = _bind("set_emin", c.c_int, c.c_long)
_set_max = _bind("set_emax", c.c_int, c.c_long)
_flags = _bind("flags_save", c.c_uint)
_restore = _bind("flags_restore", None, c.c_uint, c.c_uint)
_ops = {
    name: (arity, _bind(name, c.c_int, _ptr, *([_ptr] * arity), c.c_int))
    for arity, names in [
        (1, "sqrt sin cos tan exp log"),
        (2, "atan2 pow hypot add sub mul div"),
    ]
    for name in names.split()
}


def version() -> str:
    return _version().decode("ascii")


def reference(op: str, *args: float, bits: int = 64) -> float:
    """Round once at the requested width, with gradual underflow. atan2 takes y, x."""
    if bits not in (32, 64):
        raise ValueError(bits)
    precision, emin, emax = (24, -148, 128) if bits == 32 else (53, -1073, 1024)
    if op not in _ops:
        raise ValueError(f"unsupported operation {op!r}")
    arity, fn = _ops[op]
    if len(args) != arity:
        raise ValueError(f"{op} expects {arity} arguments")
    inputs = tuple(map(float, args))
    if bits == 32:
        inputs = tuple(c.c_float(x).value for x in inputs)
    output = _Number()
    operands = [_Number() for _ in inputs]
    with _lock:
        low, high, flags = _emin(), _emax(), _flags()
        numbers = [output, *operands]
        for value in numbers:
            _init(value, precision)
        try:
            # MPFR's significand is in [0.5, 1), so emin is one above the tiniest bit.
            if _set_min(emin) or _set_max(emax):
                raise RuntimeError("MPFR cannot represent the requested exponent range")
            for value, x in zip(operands, inputs):
                _set(value, x, _NEAREST)
            direction = fn(output, *operands, _NEAREST)
            # Preserve the first rounding direction to resolve subnormal ties.
            _subnormalize(output, direction, _NEAREST)
            return _get(output, _NEAREST)
        finally:
            for value in numbers:
                _clear(value)
            _set_min(low)
            _set_max(high)
            _restore(flags, c.c_uint(-1))


def _rank(x):
    bits = struct.unpack(">q", struct.pack(">d", x))[0]
    return -(1 << 63) - 1 - bits if bits < 0 else bits


def ulps(actual: float, expected: float) -> int | float:
    """Count representable steps, treating -0 and +0 as adjacent values."""
    if math.isnan(actual) and math.isnan(expected):
        return 0
    if not math.isfinite(actual) or not math.isfinite(expected):
        return 0 if actual == expected else math.inf
    return abs(_rank(actual) - _rank(expected))
