# Special values of complex sec, csc, and cot

Status: APPROVED (user, 2026-12-27). Implemented and proved in Azurite (`AzComplexBigExpFloat/RecipTrig.lean`, `AzComplexFloat/RecipTrig.lean`).
The rules extend the approved ones for sin, cos, and tan.

## Definition

sec z = 1/cos z, csc z = 1/sin z, cot z = cos z/sin z (DLMF 4.14.5 to 4.14.7). For z = a + bi:

- sec z = (cos(a) cosh(b) + sin(a) sinh(b) i) / (cos(a)^2 + sinh(b)^2)
- csc z = (sin(a) cosh(b) - cos(a) sinh(b) i) / (sin(a)^2 + sinh(b)^2)
- cot z = (sin(a) cos(a) - sinh(b) cosh(b) i) / (sin(a)^2 + sinh(b)^2)

The denominators are sums of squares, so nothing cancels. Among the finite numbers there is one pole, z = 0, for csc and cot; sec has none, since cos(a) is not 0 for
a rational a.

## Rules

They apply in this order.

1. **The pole.** csc(±0 ± 0i) and cot(±0 ± 0i) are ±infinity + NaN i, where the infinity has the sign of a. This is 1/(±0 ± 0i), as for the
   reciprocal. For the type without signed zeros they are NaN + NaN i, like its reciprocal of 0.
2. **b = ±infinity.** sec z and csc z are 0, and cot z is ±0 - i (b = infinity) or ±0 + i (b = -infinity), for every a, even an infinite one or NaN: |sec z| and
   |csc z| are at most 1/sinh|b|. The values are exact.
3. **Zero factors.** A part whose numerator has a zero factor (sin(±0) or sinh(±0)) is 0, even if the other number is infinite or NaN.
4. Otherwise a part is NaN if a or b is NaN or a is infinite.

**The sign of a zero part** is the sign of its numerator above: the product of the signs of the factors, where NaN counts as positive, except that sin(-infinity)
is negative.

## Table

"Finite" means finite and nonzero. For a zero part the table gives the number with its sign.

| a | b | sec z | csc z | cot z |
|---|---|---|---|---|
| ±0 | ±0 | 1 ± 0i, sign of ab | ±infinity + NaN i, sign of a | ±infinity + NaN i, sign of a |
| ±0 | finite | sech(b) ± 0i, sign of ab | ±0 - csch(b) i, sign of a | ±0 - coth(b) i, sign of a |
| finite | ±0 | sec(a) ± 0i, sign of sin(a) b | csc(a) ± 0i, sign of -cos(a) b | cot(a) ± 0i, sign of -b |
| any | ±infinity | ±0 ± 0i, signs of cos(a) and sin(a) b | ±0 ± 0i, signs of sin(a) and -cos(a) b | ±0 ± i, signs of sin(a) cos(a) and -b |
| ±0 | NaN | NaN ± 0i, sign of a | ±0 + NaN i, sign of a | ±0 + NaN i, sign of a |
| finite | NaN | NaN + NaN i | NaN + NaN i | NaN + NaN i |
| infinite or NaN | ±0 | NaN ± 0i, sign of sin(a) b | NaN ± 0i, sign of -b | NaN ± 0i, sign of -b |
| infinite or NaN | finite or NaN | NaN + NaN i | NaN + NaN i | NaN + NaN i |

For a `GaussianRational` only the finite rows matter. Its zeros have no sign: a zero part is +0, and csc 0 = cot 0 = infinity + NaN i (NaN + NaN i for the type
without signed zeros).

## Choices

- **The pole.** The value of csc or cot near 0 is infinite in every direction, but its argument depends on the direction. Along the real
  and the imaginary axis the limits are different (±infinity - 0i and 0 ± infinity i), so the reciprocal's convention is used. It is C99's 1/0.
- **Not the reciprocal of sin z or cos z.** Dividing 1 by the special values of sin and cos would give NaN + NaN i for z = NaN ± 0i and z = ±0 + NaN i. The rules
  above keep a zero part that is known, as those for sin, cos, and tan do. Wherever sin z or cos z has no NaN part, both ways agree.
- **Consistency with tan.** Where tan z is not 0, infinite, or NaN, cot z = 1/tan z; for b = ±infinity, tan z = ±0 ± i and cot z = ±0 -+ i.

*Symmetries.* f(conj(z)) = conj(f(z)) and f(-z) = ±f(z) hold, apart from the signs of zeros next to a NaN, which has no sign.

## Exact results

Let a and b be nonzero and rational. Then both parts of sec z, csc z, and cot z are irrational (proved in Azurite from the Lindemann-Weierstrass theorem:
a rational value would be a linear relation between e^(mb + kai) for different integer pairs (m, k)). If a = 0 or b = 0, the parts are 0 or values of the real
functions. So the only exact results are zeros and sec 0 = 1, and a loop that doubles the precision ends.

## Regimes that need more than the loop

- **Tiny z.** The parts of sec z are next to 1 and ab, and those of csc z and cot z next to those of 1/z, a/(a^2 + b^2) and -b/(a^2 + b^2), which may have few bits: for
  a = b = e they are 1/(2e) and -1/(2e). The leading corrections are

      sec z = 1 + z^2/2 + 5z^4/24 + 61z^6/720 + ...
      csc z = 1/z + z/6 + ...
      cot z = 1/z - z/3 - ...

  For |a| = |b| the real part of z^2 and the imaginary part of z^4 are 0, so for sec the terms with z^4 and z^6 decide: sec(e + ei) = 1 - 5e^4/6 + (e^2 - 61e^6/90) i.
  Don't form a^2 + b^2 exactly: the exponents of a and b may be very different.
- **Large |b|.** The imaginary part of cot z is next to ±1. For b > 0, -Im(cot z) - 1 = (cos(2a) - e^(-2b)) / (cosh(2b) - cos(2a)), so only the sign of
  cos(2a) - e^(-2b) is needed. (cot is tanh with a + pi/2 in place of a: -Im(cot(a + bi)) = Re(tanh(b + (a + pi/2) i)).)
- The other parts are about 2e^(-|b|) or 2 sin(2a) e^(-2|b|) for large |b|, extremely small but not next to numbers with few bits. For the type with limited exponents,
  b may be replaced by ±2^41 if it is larger.

## Tests

Let e = 2^(-10^22).

| | Real part | Imaginary part |
|---|---|---|
| sec(e + ei) | below 1 | below e^2 |
| sec(2e + ei) | above 1 | above 2e^2 |
| sec(e + 2ei) | below 1 | below 2e^2 |
| csc(e + ei) | above 1/(2e) | above -1/(2e) |
| cot(e + ei) | below 1/(2e) | below -1/(2e) |

With b = 2^70: Im(cot(1 + bi)) is above -1, since cos(2) < 0; Im(cot(1/2 + bi)) is below -1, since cos(1) > 0.
