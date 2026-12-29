> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a403393-lean

Standalone zero-import Lean `4.37.1` structural theory for [OEIS A403393](https://oeis.org/A403393) and [OEIS A402740](https://oeis.org/A402740) ([google-deepmind/formal-conjectures#12841](https://github.com/google-deepmind/formal-conjectures/pull/12841)).

## Definitions

- `a402740 n` (`OEIS A402740`): minimum of `(number of ones) - (number of mult signs)` over expressions for `n >= 1` built from `1` using `+` and `*`, defined by the exact recurrence:
  - `a(1) = 1`
  - `a(n) = min(a(n - 1) + 1, min_{d | n, 1 < d < n} (a(d) + a(n / d) - 1), min_{1 <= k <= n / 2} (a(k) + a(n - k)))`
- `IsLeastIndex m k`: `k >= 1 ∧ a(k) = m ∧ ∀ j, 1 <= j -> j < k -> a(j) ≠ m` (relational specification of `OEIS A403393(m)`).

## Proved theorems (ALL `n, m : Nat`, zero gaps)

1. **`a402740_pos`, `a402740_step_le_one`, `a402740_mul_le`, `a402740_add_le`:** exact recurrence bounds (`a(n) >= 1`, `a(n + 1) <= a(n) + 1`, `a(d * q) <= a(d) + a(q) - 1`, `a(j + k) <= a(j) + a(k)`).
2. **`le_pow_two_a402740` & `a402740_pow_two`:** sharp logarithmic lower bound `n <= 2^(a(n) - 1)` for all `n >= 1`, with exact equality `a(2^k) = k + 1` for all `k`.
3. **`exists_least_index` & `least_index_unique`:** universal existence, uniqueness, and `<= 2^(m - 1)` bound for `OEIS A403393(m)` for all `m >= 1` (via discrete IVT).
4. **`least_index_even_ge_double`:** unconditional even-case lower bound: if `IsLeastIndex m k1`, `IsLeastIndex (m + 1) k2`, and `2 | k2`, then **`2 * k1 <= k2`**.
5. **`least_index_le_double_of_gt` & `least_index_even_eq_double_of_gt`:** whenever `m < a(2 * k1)`, **`k2 <= 2 * k1`** and (for even `k2`) **`k2 = 2 * k1`**.
6. **`least_index_divisor_lower`:** composite factor reduction: if `k = d * q` (`1 < d, q`) is the least index of `m`, then `q >= r` where `r` is the least index of `m + 1 - a(d)`.

## Honest scope

- **Proved:** Exact recurrence bounds, sharp `a(2^k) = k + 1`, universal existence/uniqueness of `A403393(m)`, unconditional even-case lower bound `2 * k1 <= k2`, conditional equality `k2 = 2 * k1` under `m < a(2 * k1)`, and odd-factor reduction.
- **Open:** The full prime-or-double conjecture for all `m > 1` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA403393.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms` on all `12/12` exported theorems: strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
