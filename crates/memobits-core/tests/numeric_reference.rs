//! Deterministic arithmetic checks against independent wide integer calculations.
use memobits_core::integer::{self, Arith, IntKind};

#[test]
fn arithmetic_matches_wide_reference_at_all_widths() {
    for bits in [8, 16, 32, 64] {
        for signed in [false, true] {
            let kind = IntKind { bits, signed };
            let modulus = 1i128 << bits;
            let values = [
                kind.min(),
                kind.min() + 1,
                if signed { -1 } else { 3 },
                0,
                1,
                2,
                kind.max() / 2,
                kind.max() - 1,
                kind.max(),
            ];
            for left in values {
                for right in values {
                    for op in [Arith::Add, Arith::Sub, Arith::Mul, Arith::Div, Arith::Rem] {
                        // Unsigned 64-bit products can exceed i128.
                        let exact = match op {
                            Arith::Add => Some(left + right),
                            Arith::Sub => Some(left - right),
                            Arith::Mul => left.checked_mul(right),
                            Arith::Div if right != 0 => Some(left / right),
                            Arith::Rem if right != 0 => Some(left % right),
                            _ => continue,
                        };
                        let expected = exact.filter(|n| (kind.min()..=kind.max()).contains(n));
                        assert_eq!(
                            integer::checked(kind, op, left, right),
                            expected,
                            "{kind:?} {op:?} {left} {right}"
                        );
                        if matches!(op, Arith::Add | Arith::Sub | Arith::Mul) {
                            let residue = match op {
                                Arith::Mul => {
                                    ((left as u128) & (modulus as u128 - 1))
                                        .wrapping_mul((right as u128) & (modulus as u128 - 1))
                                        & (modulus as u128 - 1)
                                }
                                _ => exact.unwrap().rem_euclid(modulus) as u128,
                            } as i128;
                            let wrapped = if signed && residue >= modulus / 2 {
                                residue - modulus
                            } else {
                                residue
                            };
                            assert_eq!(integer::wrapping(kind, op, left, right), wrapped);
                            let saturated = exact
                                .map(|n| n.clamp(kind.min(), kind.max()))
                                .unwrap_or(kind.max());
                            assert_eq!(integer::saturating(kind, op, left, right), saturated);
                        }
                    }
                }
                for count in [0, 1, bits - 1, bits, bits + 1, u32::MAX] {
                    for left_shift in [false, true] {
                        let n = count % bits;
                        let expected = if left_shift {
                            let residue = ((left as u128) << n) & (modulus as u128 - 1);
                            let residue = residue as i128;
                            if signed && residue >= modulus / 2 {
                                residue - modulus
                            } else {
                                residue
                            }
                        } else {
                            left >> n
                        };
                        assert_eq!(
                            integer::wrapping_shift(kind, left_shift, left, count.into()),
                            expected
                        );
                        assert_eq!(
                            integer::shift(kind, left_shift, left, count.into()),
                            (count < bits).then_some(expected)
                        );
                    }
                }
            }
        }
    }
}
