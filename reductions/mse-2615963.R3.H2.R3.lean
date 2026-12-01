import OMAReductions.R_mse_2615963_R3
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Recovering the largest factor in the signed Chebyshev congruence

Write a hypothetical counterexample as n = p m, with p its largest prime factor.
Fix the signs ε(q) of the primes dividing m. Modulo each q the equation
p (m/q) ≡ ε(q) gives p D ≡ 1, where D = ∑ ε(q) m/q.
Squarefreeness makes this a congruence modulo m. The two period alternatives
imply p (p-1) ∣ m-1 or p (p+1) ∣ m+1, respectively, so p < m.
Thus each sign subset determines exactly one integer to test as p.

For n ≡ 3 mod 4, multiplying the Jacobi symbols over all ordered pairs of
distinct prime factors gives an additional exclusion. The number of factors
congruent to 3 mod 4 must itself be 1 mod 4. The remaining two hypotheses
are divisor tests indexed by the cofactor and the signs on its prime factors.
For support sizes up to 650, the signed cofactor sum is exactly one and
the support is odd. The reciprocal estimate screens both signs against
both periods of the six primes from 3 to 17. The integrality and parity lemmas follow @e-zl.

Source: https://math.stackexchange.com/questions/2615963
Credit: @Oceanswave
-/
namespace ChebyshevSupport

open Finset
private def tiny : Finset ℕ := {3,5,7,11,13,17}
private def period (pos : Bool) (p : ℕ) := if pos then p-1 else p+1
private def allowed (M : Finset ℕ) (pos : Bool) (p : ℕ) : Bool :=
  decide ((p ∈ tiny → p ∈ M) ∧ ∀ q ∈ M, ¬(q ∣ period pos p ∨ period (!pos) q ∣ period pos p))
private def weight (M : Finset ℕ) (pos : Bool) (p : ℕ) :=
  if allowed M pos p then 100000000/p+1-20326 else 0
private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919]

private def mass (M : Finset ℕ) (pos : Bool) : ℕ := (primes.map (weight M pos)).sum



private def wheel : ℕ := 557940830126698960967415390
private def screened (p : ℕ) : Bool :=
  if p≤72 then decide (Nat.Prime p ∧ p≠2) else decide (p.gcd wheel=1)
theorem pass_prime {p : ℕ} (hp : p.Prime) (notTwo : p ≠ 2) : screened p = true := by
  by_cases le : p≤72
  · simp [screened,le,hp,notTwo]
  · have fact : wheel ∣ Nat.factorial 72 := by decide +kernel
    have co := (hp.coprime_factorial_of_lt (by omega : 72<p)).coprime_dvd_right fact
    simpa only [screened,if_neg le,decide_eq_true_eq] using co
private def sieve (lo k : ℕ) := (List.range' lo k).filter (screened)
private theorem join (lo k : ℕ) : sieve 0 (lo+k) = sieve 0 lo ++ sieve lo k := by
  unfold sieve
  rw [← List.filter_append]
  exact congrArg (List.filter screened) (by
    simpa only [Nat.zero_add] using (List.range'_append_1 (s := 0) (m := lo) (n := k)).symm)
private def block0 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
set_option maxHeartbeats 0 in
private theorem sieve0 : sieve 0 60 = block0 := by decide +kernel
private def pref0 := block0
private theorem total0 : sieve 0 60 = pref0 := sieve0
private def block1 : List ℕ := [61,67,71,73,79,83,89,97,101,103,107,109,113]
set_option maxHeartbeats 0 in
private theorem sieve1 : sieve 60 60 = block1 := by decide +kernel
private def pref1 := pref0 ++ block1
private theorem total1 : sieve 0 120 = pref1 := by
  rw [show 120 = 60+60 by decide,join,total0,sieve1]
  rfl
private def block2 : List ℕ := [127,131,137,139,149,151,157,163,167,173,179]
set_option maxHeartbeats 0 in
private theorem sieve2 : sieve 120 60 = block2 := by decide +kernel
private def pref2 := pref1 ++ block2
private theorem total2 : sieve 0 180 = pref2 := by
  rw [show 180 = 120+60 by decide,join,total1,sieve2]
  rfl
private def block3 : List ℕ := [181,191,193,197,199,211,223,227,229,233,239]
set_option maxHeartbeats 0 in
private theorem sieve3 : sieve 180 60 = block3 := by decide +kernel
private def pref3 := pref2 ++ block3
private theorem total3 : sieve 0 240 = pref3 := by
  rw [show 240 = 180+60 by decide,join,total2,sieve3]
  rfl
private def block4 : List ℕ := [241,251,257,263,269,271,277,281,283,293]
set_option maxHeartbeats 0 in
private theorem sieve4 : sieve 240 60 = block4 := by decide +kernel
private def pref4 := pref3 ++ block4
private theorem total4 : sieve 0 300 = pref4 := by
  rw [show 300 = 240+60 by decide,join,total3,sieve4]
  rfl
private def block5 : List ℕ := [307,311,313,317,331,337,347,349,353,359]
set_option maxHeartbeats 0 in
private theorem sieve5 : sieve 300 60 = block5 := by decide +kernel
private def pref5 := pref4 ++ block5
private theorem total5 : sieve 0 360 = pref5 := by
  rw [show 360 = 300+60 by decide,join,total4,sieve5]
  rfl
private def block6 : List ℕ := [367,373,379,383,389,397,401,409,419]
set_option maxHeartbeats 0 in
private theorem sieve6 : sieve 360 60 = block6 := by decide +kernel
private def pref6 := pref5 ++ block6
private theorem total6 : sieve 0 420 = pref6 := by
  rw [show 420 = 360+60 by decide,join,total5,sieve6]
  rfl
private def block7 : List ℕ := [421,431,433,439,443,449,457,461,463,467,479]
set_option maxHeartbeats 0 in
private theorem sieve7 : sieve 420 60 = block7 := by decide +kernel
private def pref7 := pref6 ++ block7
private theorem total7 : sieve 0 480 = pref7 := by
  rw [show 480 = 420+60 by decide,join,total6,sieve7]
  rfl
private def block8 : List ℕ := [487,491,499,503,509,521,523]
set_option maxHeartbeats 0 in
private theorem sieve8 : sieve 480 60 = block8 := by decide +kernel
private def pref8 := pref7 ++ block8
private theorem total8 : sieve 0 540 = pref8 := by
  rw [show 540 = 480+60 by decide,join,total7,sieve8]
  rfl
private def block9 : List ℕ := [541,547,557,563,569,571,577,587,593,599]
set_option maxHeartbeats 0 in
private theorem sieve9 : sieve 540 60 = block9 := by decide +kernel
private def pref9 := pref8 ++ block9
private theorem total9 : sieve 0 600 = pref9 := by
  rw [show 600 = 540+60 by decide,join,total8,sieve9]
  rfl
private def block10 : List ℕ := [601,607,613,617,619,631,641,643,647,653,659]
set_option maxHeartbeats 0 in
private theorem sieve10 : sieve 600 60 = block10 := by decide +kernel
private def pref10 := pref9 ++ block10
private theorem total10 : sieve 0 660 = pref10 := by
  rw [show 660 = 600+60 by decide,join,total9,sieve10]
  rfl
private def block11 : List ℕ := [661,673,677,683,691,701,709,719]
set_option maxHeartbeats 0 in
private theorem sieve11 : sieve 660 60 = block11 := by decide +kernel
private def pref11 := pref10 ++ block11
private theorem total11 : sieve 0 720 = pref11 := by
  rw [show 720 = 660+60 by decide,join,total10,sieve11]
  rfl
private def block12 : List ℕ := [727,733,739,743,751,757,761,769,773]
set_option maxHeartbeats 0 in
private theorem sieve12 : sieve 720 60 = block12 := by decide +kernel
private def pref12 := pref11 ++ block12
private theorem total12 : sieve 0 780 = pref12 := by
  rw [show 780 = 720+60 by decide,join,total11,sieve12]
  rfl
private def block13 : List ℕ := [787,797,809,811,821,823,827,829,839]
set_option maxHeartbeats 0 in
private theorem sieve13 : sieve 780 60 = block13 := by decide +kernel
private def pref13 := pref12 ++ block13
private theorem total13 : sieve 0 840 = pref13 := by
  rw [show 840 = 780+60 by decide,join,total12,sieve13]
  rfl
private def block14 : List ℕ := [853,857,859,863,877,881,883,887]
set_option maxHeartbeats 0 in
private theorem sieve14 : sieve 840 60 = block14 := by decide +kernel
private def pref14 := pref13 ++ block14
private theorem total14 : sieve 0 900 = pref14 := by
  rw [show 900 = 840+60 by decide,join,total13,sieve14]
  rfl
private def block15 : List ℕ := [907,911,919,929,937,941,947,953]
set_option maxHeartbeats 0 in
private theorem sieve15 : sieve 900 60 = block15 := by decide +kernel
private def pref15 := pref14 ++ block15
private theorem total15 : sieve 0 960 = pref15 := by
  rw [show 960 = 900+60 by decide,join,total14,sieve15]
  rfl
private def block16 : List ℕ := [967,971,977,983,991,997,1009,1013,1019]
set_option maxHeartbeats 0 in
private theorem sieve16 : sieve 960 60 = block16 := by decide +kernel
private def pref16 := pref15 ++ block16
private theorem total16 : sieve 0 1020 = pref16 := by
  rw [show 1020 = 960+60 by decide,join,total15,sieve16]
  rfl
private def block17 : List ℕ := [1021,1031,1033,1039,1049,1051,1061,1063,1069]
set_option maxHeartbeats 0 in
private theorem sieve17 : sieve 1020 60 = block17 := by decide +kernel
private def pref17 := pref16 ++ block17
private theorem total17 : sieve 0 1080 = pref17 := by
  rw [show 1080 = 1020+60 by decide,join,total16,sieve17]
  rfl
private def block18 : List ℕ := [1087,1091,1093,1097,1103,1109,1117,1123,1129]
set_option maxHeartbeats 0 in
private theorem sieve18 : sieve 1080 60 = block18 := by decide +kernel
private def pref18 := pref17 ++ block18
private theorem total18 : sieve 0 1140 = pref18 := by
  rw [show 1140 = 1080+60 by decide,join,total17,sieve18]
  rfl
private def block19 : List ℕ := [1151,1153,1163,1171,1181,1187,1193]
set_option maxHeartbeats 0 in
private theorem sieve19 : sieve 1140 60 = block19 := by decide +kernel
private def pref19 := pref18 ++ block19
private theorem total19 : sieve 0 1200 = pref19 := by
  rw [show 1200 = 1140+60 by decide,join,total18,sieve19]
  rfl
private def block20 : List ℕ := [1201,1213,1217,1223,1229,1231,1237,1249,1259]
set_option maxHeartbeats 0 in
private theorem sieve20 : sieve 1200 60 = block20 := by decide +kernel
private def pref20 := pref19 ++ block20
private theorem total20 : sieve 0 1260 = pref20 := by
  rw [show 1260 = 1200+60 by decide,join,total19,sieve20]
  rfl
private def block21 : List ℕ := [1277,1279,1283,1289,1291,1297,1301,1303,1307,1319]
set_option maxHeartbeats 0 in
private theorem sieve21 : sieve 1260 60 = block21 := by decide +kernel
private def pref21 := pref20 ++ block21
private theorem total21 : sieve 0 1320 = pref21 := by
  rw [show 1320 = 1260+60 by decide,join,total20,sieve21]
  rfl
private def block22 : List ℕ := [1321,1327,1361,1367,1373]
set_option maxHeartbeats 0 in
private theorem sieve22 : sieve 1320 60 = block22 := by decide +kernel
private def pref22 := pref21 ++ block22
private theorem total22 : sieve 0 1380 = pref22 := by
  rw [show 1380 = 1320+60 by decide,join,total21,sieve22]
  rfl
private def block23 : List ℕ := [1381,1399,1409,1423,1427,1429,1433,1439]
set_option maxHeartbeats 0 in
private theorem sieve23 : sieve 1380 60 = block23 := by decide +kernel
private def pref23 := pref22 ++ block23
private theorem total23 : sieve 0 1440 = pref23 := by
  rw [show 1440 = 1380+60 by decide,join,total22,sieve23]
  rfl
private def block24 : List ℕ := [1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499]
set_option maxHeartbeats 0 in
private theorem sieve24 : sieve 1440 60 = block24 := by decide +kernel
private def pref24 := pref23 ++ block24
private theorem total24 : sieve 0 1500 = pref24 := by
  rw [show 1500 = 1440+60 by decide,join,total23,sieve24]
  rfl
private def block25 : List ℕ := [1511,1523,1531,1543,1549,1553,1559]
set_option maxHeartbeats 0 in
private theorem sieve25 : sieve 1500 60 = block25 := by decide +kernel
private def pref25 := pref24 ++ block25
private theorem total25 : sieve 0 1560 = pref25 := by
  rw [show 1560 = 1500+60 by decide,join,total24,sieve25]
  rfl
private def block26 : List ℕ := [1567,1571,1579,1583,1597,1601,1607,1609,1613,1619]
set_option maxHeartbeats 0 in
private theorem sieve26 : sieve 1560 60 = block26 := by decide +kernel
private def pref26 := pref25 ++ block26
private theorem total26 : sieve 0 1620 = pref26 := by
  rw [show 1620 = 1560+60 by decide,join,total25,sieve26]
  rfl
private def block27 : List ℕ := [1621,1627,1637,1657,1663,1667,1669]
set_option maxHeartbeats 0 in
private theorem sieve27 : sieve 1620 60 = block27 := by decide +kernel
private def pref27 := pref26 ++ block27
private theorem total27 : sieve 0 1680 = pref27 := by
  rw [show 1680 = 1620+60 by decide,join,total26,sieve27]
  rfl
private def block28 : List ℕ := [1693,1697,1699,1709,1721,1723,1733]
set_option maxHeartbeats 0 in
private theorem sieve28 : sieve 1680 60 = block28 := by decide +kernel
private def pref28 := pref27 ++ block28
private theorem total28 : sieve 0 1740 = pref28 := by
  rw [show 1740 = 1680+60 by decide,join,total27,sieve28]
  rfl
private def block29 : List ℕ := [1741,1747,1753,1759,1777,1783,1787,1789]
set_option maxHeartbeats 0 in
private theorem sieve29 : sieve 1740 60 = block29 := by decide +kernel
private def pref29 := pref28 ++ block29
private theorem total29 : sieve 0 1800 = pref29 := by
  rw [show 1800 = 1740+60 by decide,join,total28,sieve29]
  rfl
private def block30 : List ℕ := [1801,1811,1823,1831,1847]
set_option maxHeartbeats 0 in
private theorem sieve30 : sieve 1800 60 = block30 := by decide +kernel
private def pref30 := pref29 ++ block30
private theorem total30 : sieve 0 1860 = pref30 := by
  rw [show 1860 = 1800+60 by decide,join,total29,sieve30]
  rfl
private def block31 : List ℕ := [1861,1867,1871,1873,1877,1879,1889,1901,1907,1913]
set_option maxHeartbeats 0 in
private theorem sieve31 : sieve 1860 60 = block31 := by decide +kernel
private def pref31 := pref30 ++ block31
private theorem total31 : sieve 0 1920 = pref31 := by
  rw [show 1920 = 1860+60 by decide,join,total30,sieve31]
  rfl
private def block32 : List ℕ := [1931,1933,1949,1951,1973,1979]
set_option maxHeartbeats 0 in
private theorem sieve32 : sieve 1920 60 = block32 := by decide +kernel
private def pref32 := pref31 ++ block32
private theorem total32 : sieve 0 1980 = pref32 := by
  rw [show 1980 = 1920+60 by decide,join,total31,sieve32]
  rfl
private def block33 : List ℕ := [1987,1993,1997,1999,2003,2011,2017,2027,2029,2039]
set_option maxHeartbeats 0 in
private theorem sieve33 : sieve 1980 60 = block33 := by decide +kernel
private def pref33 := pref32 ++ block33
private theorem total33 : sieve 0 2040 = pref33 := by
  rw [show 2040 = 1980+60 by decide,join,total32,sieve33]
  rfl
private def block34 : List ℕ := [2053,2063,2069,2081,2083,2087,2089,2099]
set_option maxHeartbeats 0 in
private theorem sieve34 : sieve 2040 60 = block34 := by decide +kernel
private def pref34 := pref33 ++ block34
private theorem total34 : sieve 0 2100 = pref34 := by
  rw [show 2100 = 2040+60 by decide,join,total33,sieve34]
  rfl
private def block35 : List ℕ := [2111,2113,2129,2131,2137,2141,2143,2153]
set_option maxHeartbeats 0 in
private theorem sieve35 : sieve 2100 60 = block35 := by decide +kernel
private def pref35 := pref34 ++ block35
private theorem total35 : sieve 0 2160 = pref35 := by
  rw [show 2160 = 2100+60 by decide,join,total34,sieve35]
  rfl
private def block36 : List ℕ := [2161,2179,2203,2207,2213]
set_option maxHeartbeats 0 in
private theorem sieve36 : sieve 2160 60 = block36 := by decide +kernel
private def pref36 := pref35 ++ block36
private theorem total36 : sieve 0 2220 = pref36 := by
  rw [show 2220 = 2160+60 by decide,join,total35,sieve36]
  rfl
private def block37 : List ℕ := [2221,2237,2239,2243,2251,2267,2269,2273]
set_option maxHeartbeats 0 in
private theorem sieve37 : sieve 2220 60 = block37 := by decide +kernel
private def pref37 := pref36 ++ block37
private theorem total37 : sieve 0 2280 = pref37 := by
  rw [show 2280 = 2220+60 by decide,join,total36,sieve37]
  rfl
private def block38 : List ℕ := [2281,2287,2293,2297,2309,2311,2333,2339]
set_option maxHeartbeats 0 in
private theorem sieve38 : sieve 2280 60 = block38 := by decide +kernel
private def pref38 := pref37 ++ block38
private theorem total38 : sieve 0 2340 = pref38 := by
  rw [show 2340 = 2280+60 by decide,join,total37,sieve38]
  rfl
private def block39 : List ℕ := [2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399]
set_option maxHeartbeats 0 in
private theorem sieve39 : sieve 2340 60 = block39 := by decide +kernel
private def pref39 := pref38 ++ block39
private theorem total39 : sieve 0 2400 = pref39 := by
  rw [show 2400 = 2340+60 by decide,join,total38,sieve39]
  rfl
private def block40 : List ℕ := [2411,2417,2423,2437,2441,2447,2459]
set_option maxHeartbeats 0 in
private theorem sieve40 : sieve 2400 60 = block40 := by decide +kernel
private def pref40 := pref39 ++ block40
private theorem total40 : sieve 0 2460 = pref40 := by
  rw [show 2460 = 2400+60 by decide,join,total39,sieve40]
  rfl
private def block41 : List ℕ := [2467,2473,2477,2503]
set_option maxHeartbeats 0 in
private theorem sieve41 : sieve 2460 60 = block41 := by decide +kernel
private def pref41 := pref40 ++ block41
private theorem total41 : sieve 0 2520 = pref41 := by
  rw [show 2520 = 2460+60 by decide,join,total40,sieve41]
  rfl
private def block42 : List ℕ := [2521,2531,2539,2543,2549,2551,2557,2579]
set_option maxHeartbeats 0 in
private theorem sieve42 : sieve 2520 60 = block42 := by decide +kernel
private def pref42 := pref41 ++ block42
private theorem total42 : sieve 0 2580 = pref42 := by
  rw [show 2580 = 2520+60 by decide,join,total41,sieve42]
  rfl
private def block43 : List ℕ := [2591,2593,2609,2617,2621,2633]
set_option maxHeartbeats 0 in
private theorem sieve43 : sieve 2580 60 = block43 := by decide +kernel
private def pref43 := pref42 ++ block43
private theorem total43 : sieve 0 2640 = pref43 := by
  rw [show 2640 = 2580+60 by decide,join,total42,sieve43]
  rfl
private def block44 : List ℕ := [2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699]
set_option maxHeartbeats 0 in
private theorem sieve44 : sieve 2640 60 = block44 := by decide +kernel
private def pref44 := pref43 ++ block44
private theorem total44 : sieve 0 2700 = pref44 := by
  rw [show 2700 = 2640+60 by decide,join,total43,sieve44]
  rfl
private def block45 : List ℕ := [2707,2711,2713,2719,2729,2731,2741,2749,2753]
set_option maxHeartbeats 0 in
private theorem sieve45 : sieve 2700 60 = block45 := by decide +kernel
private def pref45 := pref44 ++ block45
private theorem total45 : sieve 0 2760 = pref45 := by
  rw [show 2760 = 2700+60 by decide,join,total44,sieve45]
  rfl
private def block46 : List ℕ := [2767,2777,2789,2791,2797,2801,2803,2819]
set_option maxHeartbeats 0 in
private theorem sieve46 : sieve 2760 60 = block46 := by decide +kernel
private def pref46 := pref45 ++ block46
private theorem total46 : sieve 0 2820 = pref46 := by
  rw [show 2820 = 2760+60 by decide,join,total45,sieve46]
  rfl
private def block47 : List ℕ := [2833,2837,2843,2851,2857,2861,2879]
set_option maxHeartbeats 0 in
private theorem sieve47 : sieve 2820 60 = block47 := by decide +kernel
private def pref47 := pref46 ++ block47
private theorem total47 : sieve 0 2880 = pref47 := by
  rw [show 2880 = 2820+60 by decide,join,total46,sieve47]
  rfl
private def block48 : List ℕ := [2887,2897,2903,2909,2917,2927,2939]
set_option maxHeartbeats 0 in
private theorem sieve48 : sieve 2880 60 = block48 := by decide +kernel
private def pref48 := pref47 ++ block48
private theorem total48 : sieve 0 2940 = pref48 := by
  rw [show 2940 = 2880+60 by decide,join,total47,sieve48]
  rfl
private def block49 : List ℕ := [2953,2957,2963,2969,2971,2999]
set_option maxHeartbeats 0 in
private theorem sieve49 : sieve 2940 60 = block49 := by decide +kernel
private def pref49 := pref48 ++ block49
private theorem total49 : sieve 0 3000 = pref49 := by
  rw [show 3000 = 2940+60 by decide,join,total48,sieve49]
  rfl
private def block50 : List ℕ := [3001,3011,3019,3023,3037,3041,3049]
set_option maxHeartbeats 0 in
private theorem sieve50 : sieve 3000 60 = block50 := by decide +kernel
private def pref50 := pref49 ++ block50
private theorem total50 : sieve 0 3060 = pref50 := by
  rw [show 3060 = 3000+60 by decide,join,total49,sieve50]
  rfl
private def block51 : List ℕ := [3061,3067,3079,3083,3089,3109,3119]
set_option maxHeartbeats 0 in
private theorem sieve51 : sieve 3060 60 = block51 := by decide +kernel
private def pref51 := pref50 ++ block51
private theorem total51 : sieve 0 3120 = pref51 := by
  rw [show 3120 = 3060+60 by decide,join,total50,sieve51]
  rfl
private def block52 : List ℕ := [3121,3137,3163,3167,3169]
set_option maxHeartbeats 0 in
private theorem sieve52 : sieve 3120 60 = block52 := by decide +kernel
private def pref52 := pref51 ++ block52
private theorem total52 : sieve 0 3180 = pref52 := by
  rw [show 3180 = 3120+60 by decide,join,total51,sieve52]
  rfl
private def block53 : List ℕ := [3181,3187,3191,3203,3209,3217,3221,3229]
set_option maxHeartbeats 0 in
private theorem sieve53 : sieve 3180 60 = block53 := by decide +kernel
private def pref53 := pref52 ++ block53
private theorem total53 : sieve 0 3240 = pref53 := by
  rw [show 3240 = 3180+60 by decide,join,total52,sieve53]
  rfl
private def block54 : List ℕ := [3251,3253,3257,3259,3271,3299]
set_option maxHeartbeats 0 in
private theorem sieve54 : sieve 3240 60 = block54 := by decide +kernel
private def pref54 := pref53 ++ block54
private theorem total54 : sieve 0 3300 = pref54 := by
  rw [show 3300 = 3240+60 by decide,join,total53,sieve54]
  rfl
private def block55 : List ℕ := [3301,3307,3313,3319,3323,3329,3331,3343,3347,3359]
set_option maxHeartbeats 0 in
private theorem sieve55 : sieve 3300 60 = block55 := by decide +kernel
private def pref55 := pref54 ++ block55
private theorem total55 : sieve 0 3360 = pref55 := by
  rw [show 3360 = 3300+60 by decide,join,total54,sieve55]
  rfl
private def block56 : List ℕ := [3361,3371,3373,3389,3391,3407,3413]
set_option maxHeartbeats 0 in
private theorem sieve56 : sieve 3360 60 = block56 := by decide +kernel
private def pref56 := pref55 ++ block56
private theorem total56 : sieve 0 3420 = pref56 := by
  rw [show 3420 = 3360+60 by decide,join,total55,sieve56]
  rfl
private def block57 : List ℕ := [3433,3449,3457,3461,3463,3467,3469]
set_option maxHeartbeats 0 in
private theorem sieve57 : sieve 3420 60 = block57 := by decide +kernel
private def pref57 := pref56 ++ block57
private theorem total57 : sieve 0 3480 = pref57 := by
  rw [show 3480 = 3420+60 by decide,join,total56,sieve57]
  rfl
private def block58 : List ℕ := [3491,3499,3511,3517,3527,3529,3533,3539]
set_option maxHeartbeats 0 in
private theorem sieve58 : sieve 3480 60 = block58 := by decide +kernel
private def pref58 := pref57 ++ block58
private theorem total58 : sieve 0 3540 = pref58 := by
  rw [show 3540 = 3480+60 by decide,join,total57,sieve58]
  rfl
private def block59 : List ℕ := [3541,3547,3557,3559,3571,3581,3583,3593]
set_option maxHeartbeats 0 in
private theorem sieve59 : sieve 3540 60 = block59 := by decide +kernel
private def pref59 := pref58 ++ block59
private theorem total59 : sieve 0 3600 = pref59 := by
  rw [show 3600 = 3540+60 by decide,join,total58,sieve59]
  rfl
private def block60 : List ℕ := [3607,3613,3617,3623,3631,3637,3643,3659]
set_option maxHeartbeats 0 in
private theorem sieve60 : sieve 3600 60 = block60 := by decide +kernel
private def pref60 := pref59 ++ block60
private theorem total60 : sieve 0 3660 = pref60 := by
  rw [show 3660 = 3600+60 by decide,join,total59,sieve60]
  rfl
private def block61 : List ℕ := [3671,3673,3677,3691,3697,3701,3709,3719]
set_option maxHeartbeats 0 in
private theorem sieve61 : sieve 3660 60 = block61 := by decide +kernel
private def pref61 := pref60 ++ block61
private theorem total61 : sieve 0 3720 = pref61 := by
  rw [show 3720 = 3660+60 by decide,join,total60,sieve61]
  rfl
private def block62 : List ℕ := [3727,3733,3739,3761,3767,3769,3779]
set_option maxHeartbeats 0 in
private theorem sieve62 : sieve 3720 60 = block62 := by decide +kernel
private def pref62 := pref61 ++ block62
private theorem total62 : sieve 0 3780 = pref62 := by
  rw [show 3780 = 3720+60 by decide,join,total61,sieve62]
  rfl
private def block63 : List ℕ := [3793,3797,3803,3821,3823,3833]
set_option maxHeartbeats 0 in
private theorem sieve63 : sieve 3780 60 = block63 := by decide +kernel
private def pref63 := pref62 ++ block63
private theorem total63 : sieve 0 3840 = pref63 := by
  rw [show 3840 = 3780+60 by decide,join,total62,sieve63]
  rfl
private def block64 : List ℕ := [3847,3851,3853,3863,3877,3881,3889]
set_option maxHeartbeats 0 in
private theorem sieve64 : sieve 3840 60 = block64 := by decide +kernel
private def pref64 := pref63 ++ block64
private theorem total64 : sieve 0 3900 = pref64 := by
  rw [show 3900 = 3840+60 by decide,join,total63,sieve64]
  rfl
private def block65 : List ℕ := [3907,3911,3917,3919,3923,3929,3931,3943,3947]
set_option maxHeartbeats 0 in
private theorem sieve65 : sieve 3900 60 = block65 := by decide +kernel
private def pref65 := pref64 ++ block65
private theorem total65 : sieve 0 3960 = pref65 := by
  rw [show 3960 = 3900+60 by decide,join,total64,sieve65]
  rfl
private def block66 : List ℕ := [3967,3989,4001,4003,4007,4013,4019]
set_option maxHeartbeats 0 in
private theorem sieve66 : sieve 3960 60 = block66 := by decide +kernel
private def pref66 := pref65 ++ block66
private theorem total66 : sieve 0 4020 = pref66 := by
  rw [show 4020 = 3960+60 by decide,join,total65,sieve66]
  rfl
private def block67 : List ℕ := [4021,4027,4049,4051,4057,4073,4079]
set_option maxHeartbeats 0 in
private theorem sieve67 : sieve 4020 60 = block67 := by decide +kernel
private def pref67 := pref66 ++ block67
private theorem total67 : sieve 0 4080 = pref67 := by
  rw [show 4080 = 4020+60 by decide,join,total66,sieve67]
  rfl
private def block68 : List ℕ := [4091,4093,4099,4111,4127,4129,4133,4139]
set_option maxHeartbeats 0 in
private theorem sieve68 : sieve 4080 60 = block68 := by decide +kernel
private def pref68 := pref67 ++ block68
private theorem total68 : sieve 0 4140 = pref68 := by
  rw [show 4140 = 4080+60 by decide,join,total67,sieve68]
  rfl
private def block69 : List ℕ := [4153,4157,4159,4177]
set_option maxHeartbeats 0 in
private theorem sieve69 : sieve 4140 60 = block69 := by decide +kernel
private def pref69 := pref68 ++ block69
private theorem total69 : sieve 0 4200 = pref69 := by
  rw [show 4200 = 4140+60 by decide,join,total68,sieve69]
  rfl
private def block70 : List ℕ := [4201,4211,4217,4219,4229,4231,4241,4243,4253,4259]
set_option maxHeartbeats 0 in
private theorem sieve70 : sieve 4200 60 = block70 := by decide +kernel
private def pref70 := pref69 ++ block70
private theorem total70 : sieve 0 4260 = pref70 := by
  rw [show 4260 = 4200+60 by decide,join,total69,sieve70]
  rfl
private def block71 : List ℕ := [4261,4271,4273,4283,4289,4297]
set_option maxHeartbeats 0 in
private theorem sieve71 : sieve 4260 60 = block71 := by decide +kernel
private def pref71 := pref70 ++ block71
private theorem total71 : sieve 0 4320 = pref71 := by
  rw [show 4320 = 4260+60 by decide,join,total70,sieve71]
  rfl
private def block72 : List ℕ := [4327,4337,4339,4349,4357,4363,4373]
set_option maxHeartbeats 0 in
private theorem sieve72 : sieve 4320 60 = block72 := by decide +kernel
private def pref72 := pref71 ++ block72
private theorem total72 : sieve 0 4380 = pref72 := by
  rw [show 4380 = 4320+60 by decide,join,total71,sieve72]
  rfl
private def block73 : List ℕ := [4391,4397,4409,4421,4423]
set_option maxHeartbeats 0 in
private theorem sieve73 : sieve 4380 60 = block73 := by decide +kernel
private def pref73 := pref72 ++ block73
private theorem total73 : sieve 0 4440 = pref73 := by
  rw [show 4440 = 4380+60 by decide,join,total72,sieve73]
  rfl
private def block74 : List ℕ := [4441,4447,4451,4457,4463,4481,4483,4493]
set_option maxHeartbeats 0 in
private theorem sieve74 : sieve 4440 60 = block74 := by decide +kernel
private def pref74 := pref73 ++ block74
private theorem total74 : sieve 0 4500 = pref74 := by
  rw [show 4500 = 4440+60 by decide,join,total73,sieve74]
  rfl
private def block75 : List ℕ := [4507,4513,4517,4519,4523,4547,4549]
set_option maxHeartbeats 0 in
private theorem sieve75 : sieve 4500 60 = block75 := by decide +kernel
private def pref75 := pref74 ++ block75
private theorem total75 : sieve 0 4560 = pref75 := by
  rw [show 4560 = 4500+60 by decide,join,total74,sieve75]
  rfl
private def block76 : List ℕ := [4561,4567,4583,4591,4597,4603]
set_option maxHeartbeats 0 in
private theorem sieve76 : sieve 4560 60 = block76 := by decide +kernel
private def pref76 := pref75 ++ block76
private theorem total76 : sieve 0 4620 = pref76 := by
  rw [show 4620 = 4560+60 by decide,join,total75,sieve76]
  rfl
private def block77 : List ℕ := [4621,4637,4639,4643,4649,4651,4657,4663,4673,4679]
set_option maxHeartbeats 0 in
private theorem sieve77 : sieve 4620 60 = block77 := by decide +kernel
private def pref77 := pref76 ++ block77
private theorem total77 : sieve 0 4680 = pref77 := by
  rw [show 4680 = 4620+60 by decide,join,total76,sieve77]
  rfl
private def block78 : List ℕ := [4691,4703,4721,4723,4729,4733]
set_option maxHeartbeats 0 in
private theorem sieve78 : sieve 4680 60 = block78 := by decide +kernel
private def pref78 := pref77 ++ block78
private theorem total78 : sieve 0 4740 = pref78 := by
  rw [show 4740 = 4680+60 by decide,join,total77,sieve78]
  rfl
private def block79 : List ℕ := [4751,4759,4783,4787,4789,4793,4799]
set_option maxHeartbeats 0 in
private theorem sieve79 : sieve 4740 60 = block79 := by decide +kernel
private def pref79 := pref78 ++ block79
private theorem total79 : sieve 0 4800 = pref79 := by
  rw [show 4800 = 4740+60 by decide,join,total78,sieve79]
  rfl
private def block80 : List ℕ := [4801,4813,4817,4831]
set_option maxHeartbeats 0 in
private theorem sieve80 : sieve 4800 60 = block80 := by decide +kernel
private def pref80 := pref79 ++ block80
private theorem total80 : sieve 0 4860 = pref80 := by
  rw [show 4860 = 4800+60 by decide,join,total79,sieve80]
  rfl
private def block81 : List ℕ := [4861,4871,4877,4889,4903,4909,4919]
set_option maxHeartbeats 0 in
private theorem sieve81 : sieve 4860 60 = block81 := by decide +kernel
private def pref81 := pref80 ++ block81
private theorem total81 : sieve 0 4920 = pref81 := by
  rw [show 4920 = 4860+60 by decide,join,total80,sieve81]
  rfl
set_option maxRecDepth 100000 in
theorem table_exact : ((List.range 4920).filter screened) = primes := by
  rw [List.range_eq_range']
  exact total81

open Finset
private def smallList : List ℕ := [3,5,7,11,13,17]
private def key (pos : Bool) (p : ℕ) : ℕ × List ℕ :=
  (if p ∈ tiny then p else 0, smallList.filter (fun q => decide (q ∣ period pos p ∨ period (!pos) q ∣ period pos p)))
private def accepts (M : Finset ℕ) (k : ℕ × List ℕ) : Bool :=
  decide (k.1=0 ∨ k.1∈M) && k.2.all (fun q => decide (q∉M))

private theorem key_ok (M : Finset ℕ) (sub : M⊆tiny) (pos : Bool) {p : ℕ} (np : p ≠ 0) :
    accepts M (key pos p) = allowed M pos p := by
  have small (x : ℕ) : x∈smallList ↔ x∈tiny := by simp [smallList,tiny]
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,key,allowed,Bool.and_eq_true,List.all_eq_true,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨mem,avoid⟩
    refine ⟨fun hp => ?_,fun q hq dv => avoid q ⟨(small q).mpr (sub hq),dv⟩ hq⟩
    simpa [hp,np] using mem
  · rintro ⟨mem,avoid⟩
    refine ⟨?_,fun q h hq => avoid q hq h.2⟩
    by_cases hp : p∈tiny <;> simp [hp,mem]

private abbrev Row := (ℕ × List ℕ) × ℕ
private def row (pos : Bool) (p : ℕ) : Row := (key pos p, 100000000/p+1-20326)
private def value (M : Finset ℕ) (r : Row) : ℕ := if accepts M r.1 then r.2 else 0

private def addRow (r : Row) : List Row → List Row
  | [] => [r]
  | a :: xs => if r.1 = a.1 then (a.1,r.2 + a.2) :: xs else a :: addRow r xs
private def compress : List Row → List Row
  | [] => []
  | r :: xs => addRow r (compress xs)

private theorem add_value (M : Finset ℕ) (r : Row) (L : List Row) :
    ((addRow r L).map (value M)).sum = value M r + (L.map (value M)).sum := by
  induction L with
  | nil => simp [addRow]
  | cons a xs ih =>
    by_cases h : r.1=a.1
    · by_cases yes : accepts M a.1 <;> simp [addRow,h,value,yes,Nat.add_assoc]
    · simp [addRow,h,ih,Nat.add_left_comm]
private theorem compressed_value (M : Finset ℕ) (L : List Row) :
    ((compress L).map (value M)).sum = (L.map (value M)).sum := by
  induction L with
  | nil => rfl
  | cons a xs ih => simp [compress,add_value,ih]

private theorem no_zero : 0 ∉ primes := by decide +kernel

private theorem compressed_mass (M : Finset ℕ) (sub : M⊆tiny) (pos : Bool) :
    mass M pos = ((compress (primes.map (row pos))).map (value M)).sum := by
  rw [compressed_value,List.map_map]
  unfold mass
  congr 1
  apply List.map_congr_left
  intro p hp
  have np : p≠0 := fun h => no_zero (h ▸ hp)
  simp [value,row,weight,key_ok M sub pos np]
private def minus : List Row := [((0,[3,5,7,11,13]),5101030),((0,[3,5,11]),11858900),((0,[3,5]),4386149),((0,[3,5,7,11]),8232691),((0,[3,7]),13231861),((0,[3,5,7,13]),12894529),((0,[3,11,13,17]),246),((0,[3,5,17]),7040482),((0,[3,7,11]),959081),((0,[3]),10140038),((0,[3,5,7,11,13,17]),1028753),((0,[3,7,17]),1063564),((0,[3,5,13,17]),133314),((0,[3,5,7,11,17]),286168),((0,[3,5,7,13,17]),3825807),((0,[3,17]),247598),((0,[3,5,11,17]),1452452),((0,[3,11]),564373),((0,[3,5,7,17]),490332),((0,[3,5,7]),404465),((0,[3,5,11,13,17]),103040),((0,[3,7,13]),1281620),((0,[3,5,13]),1001865),((0,[3,5,11,13]),210667),((0,[3,13]),479771),((0,[3,7,11,17]),17886),((0,[3,7,11,13]),96361),((0,[3,11,17]),247771),((17,[3,7]),5862027),((13,[3,7]),7671982),((11,[3,5,7,13]),9070584),((7,[3,5]),14265389),((5,[3,7]),19979675),((3,[3,5]),33313008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem minus_exact : compress (primes.map (row false)) = minus := by decide +kernel
private def plus : List Row := [((0,[]),11236037),((0,[3,5,11]),6100569),((0,[3,5]),9797287),((0,[3,7,13]),5346601),((0,[3]),3585685),((0,[5]),2020172),((0,[3,5,11,17]),5837884),((0,[3,5,7,13]),3963383),((0,[3,5,7,11]),3121425),((0,[3,7]),2143548),((0,[3,5,7,11,13,17]),458978),((0,[3,5,13]),1396469),((0,[3,5,7]),3075304),((0,[5,7,13]),1696145),((0,[3,5,7,13,17]),1321214),((0,[11]),4872450),((0,[3,5,7,11,13]),1446798),((0,[3,5,17]),8788254),((0,[7,13,17]),439532),((0,[3,5,13,17]),132716),((0,[3,7,17]),712990),((0,[3,5,7,11,17]),2288330),((0,[3,7,11]),1447946),((0,[7,13]),607310),((0,[3,17]),50483),((0,[3,11]),192123),((0,[5,17]),5243),((0,[5,7,11,13]),5642),((0,[3,13]),2065911),((0,[11,13]),6563),((0,[13]),264602),((0,[3,7,11,13]),150931),((0,[17]),220215),((0,[5,13]),753467),((0,[5,11]),30198),((0,[7,11,13]),43439),((0,[3,5,11,13]),756293),((0,[3,5,11,13,17]),22391),((0,[5,11,17]),33122),((0,[3,5,7,17]),53150),((0,[3,7,13,17]),84606),((0,[13,17]),205408),((17,[3,7]),5862027),((13,[3,5,11]),7671982),((11,[5]),9070584),((7,[3,5]),14265389),((5,[3]),19979675),((3,[]),33313008)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem plus_exact : compress (primes.map (row true)) = plus := by decide +kernel
private def total (M : Finset ℕ) (pos : Bool) : ℕ :=
  ((if pos then plus else minus).map (value M)).sum

private theorem total_mass (M : Finset ℕ) (sub : M⊆tiny) (pos : Bool) : mass M pos = total M pos := by
  rw [compressed_mass M sub pos]
  cases pos <;> simp [total,plus_exact,minus_exact]
private def mask0 : Finset ℕ := ∅
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound0_true : total mask0 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound0_false : total mask0 false ≤ 86780814 := by decide +kernel
private def mask1 : Finset ℕ := {3}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound1_true : total mask1 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound1_false : total mask1 false ≤ 86780814 := by decide +kernel
private def mask2 : Finset ℕ := {5}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound2_true : total mask2 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound2_false : total mask2 false ≤ 86780814 := by decide +kernel
private def mask3 : Finset ℕ := {3,5}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound3_true : total mask3 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound3_false : total mask3 false ≤ 86780814 := by decide +kernel
private def mask4 : Finset ℕ := {7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound4_true : total mask4 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound4_false : total mask4 false ≤ 86780814 := by decide +kernel
private def mask5 : Finset ℕ := {3,7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound5_true : total mask5 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound5_false : total mask5 false ≤ 86780814 := by decide +kernel
private def mask6 : Finset ℕ := {5,7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound6_true : total mask6 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound6_false : total mask6 false ≤ 86780814 := by decide +kernel
private def mask7 : Finset ℕ := {3,5,7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound7_true : total mask7 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound7_false : total mask7 false ≤ 86780814 := by decide +kernel
private def mask8 : Finset ℕ := {11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound8_true : total mask8 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound8_false : total mask8 false ≤ 86780814 := by decide +kernel
private def mask9 : Finset ℕ := {3,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound9_true : total mask9 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound9_false : total mask9 false ≤ 86780814 := by decide +kernel
private def mask10 : Finset ℕ := {5,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound10_true : total mask10 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound10_false : total mask10 false ≤ 86780814 := by decide +kernel
private def mask11 : Finset ℕ := {3,5,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound11_true : total mask11 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound11_false : total mask11 false ≤ 86780814 := by decide +kernel
private def mask12 : Finset ℕ := {7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound12_true : total mask12 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound12_false : total mask12 false ≤ 86780814 := by decide +kernel
private def mask13 : Finset ℕ := {3,7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound13_true : total mask13 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound13_false : total mask13 false ≤ 86780814 := by decide +kernel
private def mask14 : Finset ℕ := {5,7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound14_true : total mask14 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound14_false : total mask14 false ≤ 86780814 := by decide +kernel
private def mask15 : Finset ℕ := {3,5,7,11}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound15_true : total mask15 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound15_false : total mask15 false ≤ 86780814 := by decide +kernel
private def mask16 : Finset ℕ := {13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound16_true : total mask16 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound16_false : total mask16 false ≤ 86780814 := by decide +kernel
private def mask17 : Finset ℕ := {3,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound17_true : total mask17 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound17_false : total mask17 false ≤ 86780814 := by decide +kernel
private def mask18 : Finset ℕ := {5,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound18_true : total mask18 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound18_false : total mask18 false ≤ 86780814 := by decide +kernel
private def mask19 : Finset ℕ := {3,5,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound19_true : total mask19 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound19_false : total mask19 false ≤ 86780814 := by decide +kernel
private def mask20 : Finset ℕ := {7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound20_true : total mask20 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound20_false : total mask20 false ≤ 86780814 := by decide +kernel
private def mask21 : Finset ℕ := {3,7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound21_true : total mask21 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound21_false : total mask21 false ≤ 86780814 := by decide +kernel
private def mask22 : Finset ℕ := {5,7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound22_true : total mask22 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound22_false : total mask22 false ≤ 86780814 := by decide +kernel
private def mask23 : Finset ℕ := {3,5,7,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound23_true : total mask23 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound23_false : total mask23 false ≤ 86780814 := by decide +kernel
private def mask24 : Finset ℕ := {11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound24_true : total mask24 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound24_false : total mask24 false ≤ 86780814 := by decide +kernel
private def mask25 : Finset ℕ := {3,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound25_true : total mask25 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound25_false : total mask25 false ≤ 86780814 := by decide +kernel
private def mask26 : Finset ℕ := {5,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound26_true : total mask26 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound26_false : total mask26 false ≤ 86780814 := by decide +kernel
private def mask27 : Finset ℕ := {3,5,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound27_true : total mask27 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound27_false : total mask27 false ≤ 86780814 := by decide +kernel
private def mask28 : Finset ℕ := {7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound28_true : total mask28 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound28_false : total mask28 false ≤ 86780814 := by decide +kernel
private def mask29 : Finset ℕ := {3,7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound29_true : total mask29 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound29_false : total mask29 false ≤ 86780814 := by decide +kernel
private def mask30 : Finset ℕ := {5,7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound30_true : total mask30 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound30_false : total mask30 false ≤ 86780814 := by decide +kernel
private def mask31 : Finset ℕ := {3,5,7,11,13}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound31_true : total mask31 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound31_false : total mask31 false ≤ 86780814 := by decide +kernel
private def mask32 : Finset ℕ := {17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound32_true : total mask32 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound32_false : total mask32 false ≤ 86780814 := by decide +kernel
private def mask33 : Finset ℕ := {3,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound33_true : total mask33 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound33_false : total mask33 false ≤ 86780814 := by decide +kernel
private def mask34 : Finset ℕ := {5,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound34_true : total mask34 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound34_false : total mask34 false ≤ 86780814 := by decide +kernel
private def mask35 : Finset ℕ := {3,5,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound35_true : total mask35 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound35_false : total mask35 false ≤ 86780814 := by decide +kernel
private def mask36 : Finset ℕ := {7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound36_true : total mask36 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound36_false : total mask36 false ≤ 86780814 := by decide +kernel
private def mask37 : Finset ℕ := {3,7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound37_true : total mask37 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound37_false : total mask37 false ≤ 86780814 := by decide +kernel
private def mask38 : Finset ℕ := {5,7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound38_true : total mask38 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound38_false : total mask38 false ≤ 86780814 := by decide +kernel
private def mask39 : Finset ℕ := {3,5,7,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound39_true : total mask39 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound39_false : total mask39 false ≤ 86780814 := by decide +kernel
private def mask40 : Finset ℕ := {11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound40_true : total mask40 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound40_false : total mask40 false ≤ 86780814 := by decide +kernel
private def mask41 : Finset ℕ := {3,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound41_true : total mask41 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound41_false : total mask41 false ≤ 86780814 := by decide +kernel
private def mask42 : Finset ℕ := {5,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound42_true : total mask42 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound42_false : total mask42 false ≤ 86780814 := by decide +kernel
private def mask43 : Finset ℕ := {3,5,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound43_true : total mask43 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound43_false : total mask43 false ≤ 86780814 := by decide +kernel
private def mask44 : Finset ℕ := {7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound44_true : total mask44 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound44_false : total mask44 false ≤ 86780814 := by decide +kernel
private def mask45 : Finset ℕ := {3,7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound45_true : total mask45 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound45_false : total mask45 false ≤ 86780814 := by decide +kernel
private def mask46 : Finset ℕ := {5,7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound46_true : total mask46 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound46_false : total mask46 false ≤ 86780814 := by decide +kernel
private def mask47 : Finset ℕ := {3,5,7,11,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound47_true : total mask47 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound47_false : total mask47 false ≤ 86780814 := by decide +kernel
private def mask48 : Finset ℕ := {13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound48_true : total mask48 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound48_false : total mask48 false ≤ 86780814 := by decide +kernel
private def mask49 : Finset ℕ := {3,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound49_true : total mask49 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound49_false : total mask49 false ≤ 86780814 := by decide +kernel
private def mask50 : Finset ℕ := {5,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound50_true : total mask50 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound50_false : total mask50 false ≤ 86780814 := by decide +kernel
private def mask51 : Finset ℕ := {3,5,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound51_true : total mask51 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound51_false : total mask51 false ≤ 86780814 := by decide +kernel
private def mask52 : Finset ℕ := {7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound52_true : total mask52 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound52_false : total mask52 false ≤ 86780814 := by decide +kernel
private def mask53 : Finset ℕ := {3,7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound53_true : total mask53 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound53_false : total mask53 false ≤ 86780814 := by decide +kernel
private def mask54 : Finset ℕ := {5,7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound54_true : total mask54 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound54_false : total mask54 false ≤ 86780814 := by decide +kernel
private def mask55 : Finset ℕ := {3,5,7,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound55_true : total mask55 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound55_false : total mask55 false ≤ 86780814 := by decide +kernel
private def mask56 : Finset ℕ := {11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound56_true : total mask56 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound56_false : total mask56 false ≤ 86780814 := by decide +kernel
private def mask57 : Finset ℕ := {3,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound57_true : total mask57 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound57_false : total mask57 false ≤ 86780814 := by decide +kernel
private def mask58 : Finset ℕ := {5,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound58_true : total mask58 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound58_false : total mask58 false ≤ 86780814 := by decide +kernel
private def mask59 : Finset ℕ := {3,5,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound59_true : total mask59 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound59_false : total mask59 false ≤ 86780814 := by decide +kernel
private def mask60 : Finset ℕ := {7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound60_true : total mask60 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound60_false : total mask60 false ≤ 86780814 := by decide +kernel
private def mask61 : Finset ℕ := {3,7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound61_true : total mask61 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound61_false : total mask61 false ≤ 86780814 := by decide +kernel
private def mask62 : Finset ℕ := {5,7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound62_true : total mask62 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound62_false : total mask62 false ≤ 86780814 := by decide +kernel
private def mask63 : Finset ℕ := {3,5,7,11,13,17}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound63_true : total mask63 true ≤ 86780814 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bound63_false : total mask63 false ≤ 86780814 := by decide +kernel

private def masks : List (Finset ℕ) := [mask0,mask1,mask2,mask3,mask4,mask5,mask6,mask7,mask8,mask9,mask10,mask11,mask12,mask13,mask14,mask15,mask16,mask17,mask18,mask19,mask20,mask21,mask22,mask23,mask24,mask25,mask26,mask27,mask28,mask29,mask30,mask31,mask32,mask33,mask34,mask35,mask36,mask37,mask38,mask39,mask40,mask41,mask42,mask43,mask44,mask45,mask46,mask47,mask48,mask49,mask50,mask51,mask52,mask53,mask54,mask55,mask56,mask57,mask58,mask59,mask60,mask61,mask62,mask63]
private theorem masks_exact : masks.toFinset=tiny.powerset := by decide +kernel
theorem mass_bound (M : Finset ℕ) (sub : M ⊆ tiny) (pos : Bool) : mass M pos ≤ if pos then 86780814 else 86780814 := by
  rw [total_mass M sub pos]
  have mem : M ∈ masks := List.mem_toFinset.mp (masks_exact ▸ Finset.mem_powerset.mpr sub)
  have listed : ∀ a ∈ masks, total a pos ≤ if pos then 86780814 else 86780814 := by
    unfold masks
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound0_false
      · exact bound0_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound1_false
      · exact bound1_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound2_false
      · exact bound2_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound3_false
      · exact bound3_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound4_false
      · exact bound4_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound5_false
      · exact bound5_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound6_false
      · exact bound6_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound7_false
      · exact bound7_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound8_false
      · exact bound8_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound9_false
      · exact bound9_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound10_false
      · exact bound10_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound11_false
      · exact bound11_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound12_false
      · exact bound12_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound13_false
      · exact bound13_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound14_false
      · exact bound14_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound15_false
      · exact bound15_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound16_false
      · exact bound16_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound17_false
      · exact bound17_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound18_false
      · exact bound18_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound19_false
      · exact bound19_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound20_false
      · exact bound20_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound21_false
      · exact bound21_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound22_false
      · exact bound22_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound23_false
      · exact bound23_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound24_false
      · exact bound24_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound25_false
      · exact bound25_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound26_false
      · exact bound26_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound27_false
      · exact bound27_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound28_false
      · exact bound28_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound29_false
      · exact bound29_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound30_false
      · exact bound30_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound31_false
      · exact bound31_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound32_false
      · exact bound32_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound33_false
      · exact bound33_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound34_false
      · exact bound34_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound35_false
      · exact bound35_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound36_false
      · exact bound36_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound37_false
      · exact bound37_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound38_false
      · exact bound38_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound39_false
      · exact bound39_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound40_false
      · exact bound40_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound41_false
      · exact bound41_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound42_false
      · exact bound42_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound43_false
      · exact bound43_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound44_false
      · exact bound44_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound45_false
      · exact bound45_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound46_false
      · exact bound46_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound47_false
      · exact bound47_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound48_false
      · exact bound48_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound49_false
      · exact bound49_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound50_false
      · exact bound50_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound51_false
      · exact bound51_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound52_false
      · exact bound52_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound53_false
      · exact bound53_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound54_false
      · exact bound54_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound55_false
      · exact bound55_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound56_false
      · exact bound56_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound57_false
      · exact bound57_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound58_false
      · exact bound58_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound59_false
      · exact bound59_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound60_false
      · exact bound60_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound61_false
      · exact bound61_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound62_false
      · exact bound62_true
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · cases pos
      · exact bound63_false
      · exact bound63_true
    simp
  exact listed M mem

open Finset
private abbrev Cond (n : ℕ) := ∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))

private abbrev sign (n p : ℕ) : ℤ := if p-1 ∣ n-1 then 1 else -1

private theorem integral {n : ℕ} (hsq : Squarefree n) (hc : Cond n) :
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, sign n p * (n/p:ℕ)) - 1 := by
  have prodn : (∏ p ∈ n.primeFactors, (p:ℤ)) = n := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  conv_lhs => rw [← prodn]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr (fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mp hd))).isCoprime
  · intro p hp
    have single : Int.ModEq (p:ℤ) (sign n p * (n/p:ℕ)) 1 := by
      rcases hc p hp with h|h
      · simpa [sign,h.1] using h.2.2
      · simpa [sign,h.2.1] using h.2.2.neg
    have cross (q : ℕ) (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
        Int.ModEq (p:ℤ) (sign n q * (n/q:ℕ)) 0 := by
      have cp := (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hp)).mp hd))
      have dv : p ∣ n/q := Nat.dvd_div_of_mul_dvd (cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp))
      have hd : (p:ℤ) ∣ (n/q:ℕ) := by exact_mod_cast dv
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    have sum_eq : Int.ModEq (p:ℤ) (∑ q ∈ n.primeFactors, sign n q * (n/q:ℕ)) 1 := by
      rw [← Finset.add_sum_erase _ _ hp]
      convert single.add (Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun q hq =>
        Int.modEq_zero_iff_dvd.mp (cross q (mem_erase.mp hq).2 (mem_erase.mp hq).1))) using 1; simp
    exact Int.modEq_iff_dvd.mp sum_eq.symm

private theorem odd_count {n : ℕ} (odd : Odd n)
    (hz : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = 1) : Odd n.primeFactors.card := by
  have term (p : ℕ) (hm : p ∈ n.primeFactors) : Int.ModEq 2 (sign n p*(n/p:ℕ)) 1 := by
    have h : Odd (n/p*p) := (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hm)).symm ▸ odd
    obtain ⟨t,ht⟩ := (Nat.odd_mul.mp h).1
    unfold Int.ModEq sign
    rw [ht]
    push_cast
    split_ifs <;> omega
  have tot := Int.ModEq.sum term
  rw [hz] at tot
  simp only [sum_const,nsmul_eq_mul,mul_one] at tot
  change (1:ℤ)%2 = (n.primeFactors.card:ℤ)%2 at tot
  exact Nat.odd_iff.mpr (by omega)

private theorem sum_list_le (w : ℕ → ℕ) (L : List ℕ) :
    (∑ p ∈ L.toFinset, w p) ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem h]; omega
    · rw [Finset.sum_insert h]; omega

private def part (n : ℕ) (pos : Bool) :=
  n.primeFactors.filter (fun p => decide (p-1 ∣ n-1) = pos)

private theorem certificate {n : ℕ} (hn : 1<n) (odd : Odd n) (hc : Cond n)
    (pos : Bool) :
    100000000 * (∑ p ∈ part n pos, n/p) ≤ n*(n.primeFactors.card*20326+86780814) := by
  classical
  let M := part n pos ∩ tiny
  let S := part n pos
  have facts (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors ∧ period pos p ∣ n-1 := by
    obtain ⟨mem,sg⟩ := mem_filter.mp hp
    refine ⟨mem,?_⟩
    rcases hc p mem with A|B
    · simp [← sg,A.1,period]
    · simpa [← sg,B.2.1,period] using B.1
  have allow (p : ℕ) (hp : p ∈ S) : allowed M pos p = true := by
    apply decide_eq_true
    refine ⟨fun h => mem_inter.mpr ⟨hp,h⟩,?_⟩
    intro q hq dvd
    have qpart : q∈S := (mem_inter.mp hq).1
    have qm := (facts q qpart).1
    have nq := Nat.dvd_of_mem_primeFactors qm
    rcases dvd with dvd|opp
    ·
      have dec := dvd.trans (facts p hp).2
      have one : q ∣ 1 := by
        have e : n-(n-1)=1 := by omega
        exact e ▸ Nat.dvd_sub nq dec
      exact (Nat.prime_of_mem_primeFactors qm).not_dvd_one one
    · have bad := opp.trans (facts p hp).2
      obtain ⟨_,sg⟩ := mem_filter.mp qpart
      rcases hc q qm with A|B
      · exact A.2.1 (by simpa [← sg,A.1,period] using bad)
      · exact B.2.1 (by simpa [← sg,B.2.1,period] using bad)
  have cut (p : ℕ) (hp : p ∈ S) (miss : p ∉ primes.toFinset) : weight M pos p=0 := by
    have mem := (facts p hp).1
    have prime := Nat.prime_of_mem_primeFactors mem
    have oddp := ((Nat.odd_mul.mp ((Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors mem)).symm ▸ odd)).2)
    have big : 4920≤p := by
      by_contra! lt
      apply miss
      apply List.mem_toFinset.mpr
      rw [← table_exact,List.mem_filter,List.mem_range]
      exact ⟨lt,pass_prime prime (fun e => by subst p; exact (by decide : ¬Odd 2) oddp)⟩
    have quot : 100000000/p<20326 := (Nat.div_lt_iff_lt_mul prime.pos).mpr (by omega)
    simp [weight,allow p hp,show 100000000/p+1-20326=0 by omega]
  have massle : (∑ p ∈ S, weight M pos p) ≤ mass M pos := by
    have eq : (∑ p ∈ S ∩ primes.toFinset, weight M pos p) = ∑ p ∈ S, weight M pos p :=
      sum_subset inter_subset_left (fun p hp out => cut p hp
        (fun inside => out (mem_inter.mpr ⟨hp,inside⟩)))
    rw [← eq]
    exact (sum_le_sum_of_subset inter_subset_right).trans (sum_list_le _ primes)
  have point (p : ℕ) (hm : p ∈ S) : 100000000*(n/p) ≤ n*(20326+weight M pos p) := by
    have mem := (facts p hm).1
    have h := Nat.lt_mul_div_succ 100000000 (Nat.prime_of_mem_primeFactors mem).pos
    have cmp : 100000000/p+1 ≤ 20326+weight M pos p := by
      simp only [weight,allow p hm,if_true]; omega
    calc
      _ ≤ (p*(20326+weight M pos p))*(n/p) :=
        Nat.mul_le_mul_right _ (h.le.trans (Nat.mul_le_mul_left p cmp))
      _ = _ := by rw [mul_right_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors mem)]
  have score := mass_bound M inter_subset_right pos
  have num : S.card ≤ n.primeFactors.card := card_filter_le ..
  calc
    _ ≤ ∑ p ∈ S, n*(20326+weight M pos p) := by
      rw [mul_sum]; exact sum_le_sum point
    _ = n*(S.card*20326+∑ p ∈ S,weight M pos p) := by rw [← mul_sum,sum_add_distrib]; simp
    _ ≤ n*(n.primeFactors.card*20326+86780814) := by
      apply Nat.mul_le_mul_left
      cases pos <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Any odd squarefree signed candidate with between five and 650 distinct
prime factors satisfies the *exact* signed cofactor identity and has odd support. -/
theorem exact_and_odd {n : ℕ} (hn : 1<n) (sq : Squarefree n) (odd : Odd n)
    (least : 5 ≤ n.primeFactors.card) (small : n.primeFactors.card ≤ 650) (hc : Cond n) :
    (∑ p ∈ n.primeFactors, (if p-1 ∣ n-1 then (1:ℤ) else -1)*(n/p:ℕ)) = 1 ∧
      Odd n.primeFactors.card := by
  let P := ∑ p ∈ part n true, n/p
  let N := ∑ p ∈ part n false, n/p
  have sumsplit : (∑ p ∈ n.primeFactors, sign n p*(n/p:ℕ)) = (P:ℤ)-N := by
    dsimp only [P,N,part]
    rw [Nat.cast_sum,Nat.cast_sum,sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p-1 ∣ n-1 <;> simp [h,sign]
  have prodMin : 3^n.primeFactors.card ≤ n := by
    have lower (p : ℕ) (h : p ∈ n.primeFactors) : 3 ≤ p := by
      have pp := Nat.prime_of_mem_primeFactors h
      have op := (Nat.odd_mul.mp ((Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)).symm ▸ odd)).2
      have lb := pp.two_le
      rw [Nat.odd_iff] at op
      omega
    have prod := Finset.prod_le_prod' lower
    simp only [prod_const,Nat.prod_primeFactors_of_squarefree sq] at prod
    exact prod
  have positive : 100000000 * P ≤ n*(n.primeFactors.card*20326+86780814) := certificate hn odd hc true
  have negative : 100000000 * N ≤ n*(n.primeFactors.card*20326+86780814) := certificate hn odd hc false
  have cap : n.primeFactors.card*20326+86780814 ≤ 99992714 := by omega
  have pscore := positive.trans (Nat.mul_le_mul_left n cap)
  have nscore := negative.trans (Nat.mul_le_mul_left n cap)
  have hp : P < n := by omega
  have hn' : N+1 < n := by
    by_cases nine : 9 ≤ n.primeFactors.card
    · have big := (Nat.pow_le_pow_right (by decide : 0<3) nine).trans prodMin
      norm_num at big
      omega
    · have cap8 : n.primeFactors.card*20326+86780814 ≤ 86943422 := by omega
      have ns := negative.trans (Nat.mul_le_mul_left n cap8)
      have base := (Nat.pow_le_pow_right (by decide : 0<3) least).trans prodMin
      norm_num at base
      omega
  have dv := integral sq hc
  rw [sumsplit] at dv
  have eq : (P:ℤ)-N=1 := by
    rcases lt_trichotomy ((P:ℤ)-N) 1 with hh|hh|hh
    · have bad := Int.le_of_dvd (by omega : 0 < -((P:ℤ)-N-1)) (dvd_neg.mpr dv)
      omega
    · exact hh
    · have bad := Int.le_of_dvd (by omega : 0 < (P:ℤ)-N-1) dv
      omega
  exact ⟨sumsplit.trans eq,odd_count odd (sumsplit.trans eq)⟩


open Finset
/-- Removing any prime factor converts the signed identity into an ordinary
integer equation for that factor. -/
theorem split_identity {n p m : ℕ} (pp : p.Prime) (hm : 0 < m) (eq : p*m=n)
    (sq : Squarefree n) (s : Finset ℕ)
    (hs : ∀ q ∈ m.primeFactors, q ∈ s ↔ q-1 ∣ n-1)
    (identity : (∑ q ∈ n.primeFactors,
      (if q-1 ∣ n-1 then (1:ℤ) else -1)*(n/q:ℕ)) = 1) :
    (p:ℤ)*(∑ q ∈ m.primeFactors, (if q ∈ s then (1:ℤ) else -1)*(m/q:ℕ)) +
      (if p-1 ∣ n-1 then (1:ℤ) else -1)*m=1 := by
  have cop := Nat.coprime_of_squarefree_mul (show Squarefree (p*m) by rwa [eq])
  have notin : p ∉ m.primeFactors := fun mem => pp.not_dvd_one
    (cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (Nat.dvd_of_mem_primeFactors mem))
  have split : n.primeFactors=insert p m.primeFactors := by
    rw [← eq,Nat.primeFactors_mul pp.ne_zero hm.ne',pp.primeFactors,Finset.singleton_union]
  have divp : n/p=m := by rw [← eq,Nat.mul_div_cancel_left _ pp.pos]
  rw [split,Finset.sum_insert notin,divp] at identity
  rw [mul_sum,add_comm]
  convert identity using 2
  apply Finset.sum_congr rfl
  intro q hq
  have divq : p*(m/q)=n/q := (Nat.mul_div_assoc p (Nat.dvd_of_mem_primeFactors hq)).symm.trans
    (congrArg (fun x => x/q) eq)
  have cast : (p:ℤ)*(m/q:ℕ)=(n/q:ℕ) := by exact_mod_cast divq
  by_cases incl : q ∈ s
  · simp only [if_pos incl,if_pos ((hs q hq).mp incl),one_mul,cast]
  · have h := mt (hs q hq).mpr incl
    simp only [if_neg incl,if_neg h,neg_one_mul,mul_neg,cast]

/-- The lifted period divides the signed cofactor sum with the largest prime removed. -/
theorem signed_period {p m d : ℤ} (hp : p≠0) :
    (p*d + m=1 → p*(p-1) ∣ m-1 → p-1 ∣ d) ∧
    (p*d - m=1 → p*(p+1) ∣ m+1 → p+1 ∣ d) := by
  constructor
  · rintro eq ⟨q,hq⟩
    refine ⟨-q,?_⟩
    apply mul_left_cancel₀ hp
    linear_combination eq-hq
  · rintro eq ⟨q,hq⟩
    refine ⟨q,?_⟩
    apply mul_left_cancel₀ hp
    linear_combination eq+hq

open Finset

/-- A uniform signed residue of the primes fixes the residue of the number
of prime divisors whenever the exact cofactor identity holds. -/
theorem common_residue {n : ℕ} (d a : ℤ) (e : ℕ → ℤ)
    (exactSum : (∑ p ∈ n.primeFactors, e p * ((n/p:ℕ):ℤ)) = 1)
    (cong : ∀ p ∈ n.primeFactors, Int.ModEq d (e p) (a*p)) :
    Int.ModEq d 1 ((n.primeFactors.card:ℤ)*(a*n)) := by
  have terms (p : ℕ) (hp : p ∈ n.primeFactors) :
      Int.ModEq d (e p * ((n/p:ℕ):ℤ)) (a*n) := by
    have eq : (p:ℤ)*((n/p:ℕ):ℤ) = n := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    simpa only [mul_assoc,eq] using (cong p hp).mul_right ((n/p:ℕ):ℤ)
  have sum := Int.ModEq.sum terms
  simpa only [exactSum,sum_const,nsmul_eq_mul] using sum

theorem support_mod_four_of_exact {n : ℕ} (hn : 1<n) (odd : Odd n) (r : n%4=3)
    (signs : ∀ p ∈ n.primeFactors, (p-1) ∣ n-1 ∨ (p+1) ∣ n-1)
    (sum : (∑ p ∈ n.primeFactors, (if p-1∣n-1 then (1:ℤ) else -1)*((n/p:ℕ):ℤ)) = 1) :
    n.primeFactors.card % 4 = 1 := by
  have no : ¬ 4 ∣ n-1 := by omega
  have signsMod (p : ℕ) (hp : p ∈ n.primeFactors) :
      Int.ModEq 4 (if p-1∣n-1 then (1:ℤ) else -1) ((-1:ℤ)*p) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have op := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have lb := prime.two_le
    by_cases pos : p-1∣n-1
    · have np : ¬ 4 ∣ p-1 := fun dv => no (dv.trans pos)
      simp only [if_pos pos,neg_one_mul,Int.ModEq]
      omega
    · have neg := (signs p hp).resolve_left pos
      have np : ¬4 ∣ p+1 := fun dv => no (dv.trans neg)
      simp only [if_neg pos,neg_one_mul,Int.ModEq]
      omega
  have total := common_residue 4 (-1) _ sum signsMod
  have nr : Int.ModEq 4 ((-1:ℤ)*n) 1 := by simp only [neg_one_mul,Int.ModEq]; omega
  have res := total.trans (nr.mul_left (n.primeFactors.card:ℤ))
  simp only [mul_one,Int.ModEq] at res
  omega

end ChebyshevSupport

namespace SignedGiuga

theorem pair_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (f : ℕ → ℕ → ℤ) :
    (∏ p ∈ insert a s, ∏ q ∈ (insert a s).erase p, f p q) = (∏ p ∈ s, ∏ q ∈ s.erase p, f p q) * ∏ p ∈ s, (f a p * f p a) := by
  classical
  rw [Finset.prod_insert ha, Finset.erase_insert ha]
  have h (p : ℕ) (hp : p ∈ s) : (insert a s).erase p = insert a (s.erase p) := by
    exact Finset.erase_insert_of_ne (show a ≠ p from fun h => ha (h ▸ hp))
  have hr : (∏ p ∈ s, ∏ q ∈ (insert a s).erase p, f p q) =
      ∏ p ∈ s, (f p a * ∏ q ∈ s.erase p, f p q) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [h p hp, Finset.prod_insert (fun hh => ha (Finset.mem_of_mem_erase hh))]
  rw [hr, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem pair_sign {s : Finset ℕ} (f : ℕ → ℕ → ℤ)
    (hr : ∀ a ∈ s, ∀ p ∈ s, a ≠ p → f a p * f p a =
      if a % 4 = 3 ∧ p % 4 = 3 then -1 else 1) :
    (∏ p ∈ s, ∏ q ∈ s.erase p, f p q) = (-1 : ℤ) ^ ((s.filter (fun p => p % 4 = 3)).card).choose 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [pair_insert ha, ih (fun x hx y hy => hr x (by simp [hx]) y (by simp [hy]))]
    have he := Finset.prod_congr (s₁ := s) rfl (fun p hp =>
      hr a (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) (fun h => ha (h ▸ hp)))
    rw [he]
    by_cases h : a % 4 = 3
    · have heq : ((insert a s).filter (fun p => p % 4 = 3)).card = (s.filter (fun p => p % 4 = 3)).card + 1 := by simp [ Finset.filter_insert, h,ha]
      rw [heq, Nat.choose_succ_succ, pow_add]
      simp only [h,true_and,Nat.choose_one_right]
      rw [← Finset.prod_filter]
      simp [ mul_comm]
    · simp [ Finset.filter_insert,h]

theorem reciprocity_pair {a p : ℕ} (ha : a.Prime) (hp : p.Prime)
    (ha2 : a ≠ 2) (hp2 : p ≠ 2) (hd : a ≠ p) :
    jacobiSym (a : ℤ) p * jacobiSym (p : ℤ) a =
      if a % 4 = 3 ∧ p % 4 = 3 then -1 else 1 := by
  let : Fact a.Prime := ⟨ha⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.quadratic_reciprocity ha2 hp2 hd]
  have hao := (ha.eq_two_or_odd.resolve_left ha2)
  have hpo := (hp.eq_two_or_odd.resolve_left hp2)
  rw [pow_mul]
  by_cases aa : a % 4 = 3
  · have hh : Odd (a/2) := by rw [Nat.odd_iff]; omega
    rw [hh.neg_one_pow]
    by_cases pp : p % 4 = 3
    · have hh' : Odd (p/2) := by rw [Nat.odd_iff]; omega
      simp [aa,pp,hh'.neg_one_pow]
    · have hh' : Even (p/2) := by rw [Nat.even_iff]; omega
      simp [aa,pp,hh'.neg_one_pow]
  · have hh : Even (a/2) := by rw [Nat.even_iff]; omega
    simp [aa,hh.neg_one_pow]

theorem product_row (s : Finset ℕ) (p : ℕ) :
    (∏ q ∈ s, jacobiSym (q : ℤ) p) = jacobiSym ((∏ q ∈ s, q : ℕ) : ℤ) p := by
  induction s using Finset.induction with
  | empty => simp [jacobiSym.one_left]
  | insert a s ha ih => simp [Finset.prod_insert ha,ih,jacobiSym.mul_left]

theorem reciprocity_support {n : ℕ} (hs : Squarefree n) (ho : Odd n) :
    (∏ p ∈ n.primeFactors, jacobiSym ((n / p : ℕ) : ℤ) p) =
      (-1 : ℤ) ^ ((n.primeFactors.filter (fun p => p % 4 = 3)).card).choose 2 := by
  have pair := pair_sign (s := n.primeFactors) (fun p q => jacobiSym (q : ℤ) p)
    (fun a ha p hp hap => by
      have A := Nat.mem_primeFactors.mp ha
      have P := Nat.mem_primeFactors.mp hp
      rw [mul_comm]
      exact reciprocity_pair A.1 P.1 (fun h => (Nat.not_even_iff_odd.mpr ho)
        (even_iff_two_dvd.mpr (h ▸ A.2.1))) (fun h => (Nat.not_even_iff_odd.mpr ho)
        (even_iff_two_dvd.mpr (h ▸ P.2.1))) hap)
  rw [← pair]
  apply Finset.prod_congr rfl
  intro p hp
  rw [product_row]
  have H := Finset.prod_erase_mul n.primeFactors (fun q => q) hp
  rw [Nat.prod_primeFactors_of_squarefree hs] at H
  have div : n / p = ∏ q ∈ n.primeFactors.erase p, q := by
    nth_rw 1 [← H]
    exact Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos
  rw [div]

theorem residue_count (s : Finset ℕ) (h : ∀ p ∈ s, Odd p) :
    (∏ p ∈ s, p) % 4 = if (s.filter (fun p => p % 4 = 3)).card % 2 = 0 then 1 else 3 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p s hp ih =>
    have ih' := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have ho := Nat.odd_iff.mp (h p (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hp, Nat.mul_mod,ih']
    by_cases hh : p % 4 = 3
    · have ht : ((insert p s).filter (fun p => p % 4 = 3)).card = (s.filter (fun p => p % 4 = 3)).card + 1 := by simp [Finset.filter_insert,hh,hp]
      rw [ht,hh]; split_ifs <;> omega
    · have ht : ((insert p s).filter (fun p => p % 4 = 3)).card = (s.filter (fun p => p % 4 = 3)).card := by simp [Finset.filter_insert,hh]
      have hh' : p % 4 = 1 := by omega
      rw [ht,hh']; split_ifs <;> decide

theorem choose_mod_four (t : ℕ) (h : (-1 : ℤ) ^ t.choose 2 = 1) : t % 4 < 2 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hs : t < 4
    · interval_cases t <;> norm_num [Nat.choose] at *
    · obtain ⟨k, rfl⟩ : ∃ k, t = k+4 := ⟨t-4, by omega⟩
      have hd : (k+4).choose 2 = k.choose 2 + 2*(2*k+3) := by
        have step (m : ℕ) : (m+1).choose 2 = m + m.choose 2 := by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1
        rw [step (k+3),step (k+2),step (k+1),step k]
        ring
      rw [hd,pow_add,pow_mul] at h
      norm_num at h
      have hh := ih k (by omega) h
      omega

/-- For n = 3 mod 4, reciprocity forces one mod four prime factors that are three mod four. -/
theorem support_mod_four {n : ℕ} (hs : Squarefree n) (hn : n % 4 = 3)
    (hc : ∀ p ∈ n.primeFactors,
      Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) 1 ∨
      ((p+1) ∣ (n-1) ∧ Int.ModEq (p : ℤ) ((n/p : ℕ) : ℤ) (-1))) :
    (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 1 := by
  have ho : Odd n := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hn)
  have hodd (p : ℕ) (hp : p ∈ n.primeFactors) : Odd p := by
    exact ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hw (p : ℕ) (hp : p ∈ n.primeFactors) : jacobiSym ((n/p : ℕ) : ℤ) p = 1 := by
    rcases hc p hp with h | ⟨hd,h⟩
    · exact (jacobiSym.mod_left' h).trans (jacobiSym.one_left p)
    · have h3 : p % 4 ≠ 3 := by
        intro h3
        have h₄ : 4 ∣ p + 1 := by omega
        have := h₄.trans hd
        omega
      have h1 : p % 4 = 1 := by have := Nat.odd_iff.mp (hodd p hp); omega
      rw [jacobiSym.mod_left' h, jacobiSym.at_neg_one (hodd p hp)]
      exact ZMod.χ₄_nat_one_mod_four h1
  have he := reciprocity_support hs ho
  rw [Finset.prod_eq_one hw] at he
  have hlt := choose_mod_four _ he.symm
  have hm := residue_count _ hodd
  rw [Nat.prod_primeFactors_of_squarefree hs,hn] at hm
  split_ifs at hm <;> omega

end SignedGiuga
namespace SignedReconstruction

theorem reconstruct {m p : ℕ} (hm : Squarefree m) (hp : p < m) (s : Finset ℕ)
    (h : ∀ q ∈ m.primeFactors, Int.ModEq (q : ℤ) ((p : ℤ) * ((m/q : ℕ) : ℤ))
      (if q ∈ s then 1 else -1)) : let d : ℤ := ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)
    ((d : ZMod m)⁻¹).val = p := by
  intro d
  have divis : (m : ℤ) ∣ 1 - d * p := by
    have pro : (∏ q ∈ m.primeFactors, (q : ℤ)) = m := by
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hm]
    conv_lhs => rw [← pro]
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hh
      exact ((Nat.prime_of_mem_primeFactors ha).coprime_iff_not_dvd.mpr
        (fun hab => hh ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors ha)
          (Nat.prime_of_mem_primeFactors hb)).mp hab))).isCoprime
    · intro q hq
      apply Int.ModEq.dvd
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      push_cast
      dsimp only [d]
      push_cast
      rw [Finset.sum_eq_single_of_mem q hq]
      · have hh := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h q hq)
        push_cast at hh
        by_cases hs : q ∈ s
        · simpa [hs,mul_comm] using hh
        · simp [hs] at hh ⊢
          linear_combination -hh
      · intro a ha hne
        have cop := (Nat.prime_of_mem_primeFactors ha).coprime_iff_not_dvd.mpr
          (fun h => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors ha)
            (Nat.prime_of_mem_primeFactors hq)).mp h))
        have dv : q ∣ m/a := Nat.dvd_div_of_mul_dvd (cop.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors hq))
        rw [← Int.natCast_ediv, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr dv,mul_zero]
  have eqn := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_of_dvd divis)
  push_cast at eqn
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ eqn,ZMod.val_natCast_of_lt hp]

end SignedReconstruction
namespace SignedReconstruction

theorem plus_period (p m : ℤ) : p-1 ∣ p*m-1 ↔ p-1 ∣ m-1 := by
  rw [show p*m-1 = (p-1)*m+(m-1) by ring, dvd_add_right (dvd_mul_right _ _)]

theorem minus_period (p m : ℤ) : p+1 ∣ p*m-1 ↔ p+1 ∣ m+1 := by
  rw [show p*m-1 = (p+1)*m+(-(m+1)) by ring, dvd_add_right (dvd_mul_right _ _),dvd_neg]

theorem positive_lift {p m : ℤ} (per : p-1 ∣ p*m-1) (r : Int.ModEq p m 1) :
    p*(p-1) ∣ m-1 := by
  have cp : IsCoprime p (p-1) := ⟨1,-1,by ring⟩
  exact cp.mul_dvd r.symm.dvd ((plus_period p m).mp per)

theorem negative_lift {p m : ℤ} (per : p+1 ∣ p*m-1) (r : Int.ModEq p m (-1)) :
    p*(p+1) ∣ m+1 := by
  have cp : IsCoprime p (p+1) := ⟨-1,1,by ring⟩
  exact cp.mul_dvd (by simpa using r.symm.dvd) ((minus_period p m).mp per)

end SignedReconstruction

namespace OMA.R_mse_2615963_R3_H2_R3

open SignedReconstruction

/-- Test each signed cofactor by modular inversion. In the positive branch the corrected
cofactor m-1 must have both p and p-1 as coprime factors. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Squarefree m → Odd m → 4 ≤ m.primeFactors.card →
    ∀ s ∈ m.primeFactors.powerset,
      let d : ℤ := ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)
      let p := ((d : ZMod m)⁻¹).val
      let n := p*m
      (p.Prime ∧ (∀ q ∈ m.primeFactors, q < p) ∧
        (n % 4 = 3 → (n.primeFactors.filter (fun q => q % 4 = 3)).card % 4 = 1) ∧
        ∀ q ∈ m.primeFactors, if q ∈ s then (q-1) ∣ (n-1) ∧ ¬(q+1) ∣ (n-1)
          else (q+1) ∣ (n-1) ∧ ¬(q-1) ∣ (n-1)) →
      (n.primeFactors.card ≤ 650 → Odd n.primeFactors.card ∧
        (n%4=3 → n.primeFactors.card%4=1) ∧
        (p:ℤ)*d + (if p-1 ∣ n-1 then (1:ℤ) else -1)*m=1 ∧
        (p:ℤ)-(if p-1 ∣ n-1 then (1:ℤ) else -1) ∣ d) →
      ¬ ((p : ℤ)*(p-1) ∣ (m : ℤ)-1 ∧ ¬ ((p : ℤ)+1) ∣ (m : ℤ)+1)

/-- In the negative branch the recovered p and its successor must both divide m+1. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Squarefree m → Odd m → 4 ≤ m.primeFactors.card →
    ∀ s ∈ m.primeFactors.powerset,
      let d : ℤ := ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)
      let p := ((d : ZMod m)⁻¹).val
      let n := p*m
      (p.Prime ∧ (∀ q ∈ m.primeFactors, q < p) ∧
        (n % 4 = 3 → (n.primeFactors.filter (fun q => q % 4 = 3)).card % 4 = 1) ∧
        ∀ q ∈ m.primeFactors, if q ∈ s then (q-1) ∣ (n-1) ∧ ¬(q+1) ∣ (n-1)
          else (q+1) ∣ (n-1) ∧ ¬(q-1) ∣ (n-1)) →
      (n.primeFactors.card ≤ 650 → Odd n.primeFactors.card ∧
        (n%4=3 → n.primeFactors.card%4=1) ∧
        (p:ℤ)*d + (if p-1 ∣ n-1 then (1:ℤ) else -1)*m=1 ∧
        (p:ℤ)-(if p-1 ∣ n-1 then (1:ℤ) else -1) ∣ d) →
      ¬ ((p : ℤ)*(p+1) ∣ (m : ℤ)+1 ∧ ¬ ((p : ℤ)-1) ∣ (m : ℤ)-1)

theorem main : H1 → H2 → OMA.R_mse_2615963_R3.H2 := by
  classical
  intro h₁ h₂ n hn hnp sq odd hc cond
  let P := n.primeFactors
  have ne : P.Nonempty := Finset.card_pos.mp (by dsimp [P]; omega)
  let p := P.max' ne
  have hpm : p ∈ n.primeFactors := Finset.max'_mem P ne
  have pp := Nat.prime_of_mem_primeFactors hpm
  let m := n / p
  have prod : p*m = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hpm)
  have md : m ∣ n := ⟨p, by rw [← prod, Nat.mul_comm]⟩
  have hm : 1 < m := by
    by_contra! small
    interval_cases m <;> simp_all
  have square : Squarefree m := sq.squarefree_of_dvd md
  have om : Odd m := odd.of_dvd_nat md
  have oddp : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)
  have p3 : 3 ≤ p := by have := pp.two_le; have := Nat.odd_iff.mp oddp; omega
  have cm : 4 ≤ m.primeFactors.card := by
    have he : n.primeFactors = {p} ∪ m.primeFactors := by
      rw [← prod, Nat.primeFactors_mul pp.ne_zero (by omega : m ≠ 0), pp.primeFactors]
    have bound := Finset.card_union_le ({p} : Finset ℕ) m.primeFactors
    rw [he] at hc
    simp only [Finset.card_singleton] at bound
    omega
  have inclusion : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono md (by omega)
  have below (q : ℕ) (hq : q ∈ m.primeFactors) : q < p := by
    apply lt_of_le_of_ne (Finset.le_max' P q (inclusion hq))
    intro eq
    have hpdm : p ∣ m := Eq.mp (congrArg (fun a : ℕ => a ∣ m) eq) (Nat.dvd_of_mem_primeFactors hq)
    have cp := Nat.coprime_of_squarefree_mul (show Squarefree (p*m) by rwa [prod])
    exact pp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hpdm)
  have castN : ((n-1 : ℕ) : ℤ) = (p : ℤ)*m-1 := by
    rw [Int.natCast_sub hn.le,← Nat.cast_mul,prod]
    rfl
  have positivePeriod :
      (p-1 ∣ n-1) ↔ ((p : ℤ)-1 ∣ (p : ℤ)*m-1) := by
    rw [← Int.natCast_dvd_natCast,castN,Int.natCast_sub pp.one_lt.le]
    rfl
  have negativePeriod :
      (p+1 ∣ n-1) ↔ ((p : ℤ)+1 ∣ (p : ℤ)*m-1) := by
    rw [← Int.natCast_dvd_natCast,castN, Nat.cast_add]
    rfl
  have last :
      ((p : ℤ)*((p : ℤ)-1) ∣ (m : ℤ)-1 ∧ ¬((p : ℤ)+1) ∣ (m : ℤ)+1) ∨
      ((p : ℤ)*((p : ℤ)+1) ∣ (m : ℤ)+1 ∧ ¬((p : ℤ)-1) ∣ (m : ℤ)-1) := by
    rcases cond p hpm with h | h
    · exact Or.inl ⟨positive_lift (positivePeriod.mp h.1) h.2.2,
        fun z => h.2.1 (negativePeriod.mpr ((minus_period _ _).mpr z))⟩
    · exact Or.inr ⟨negative_lift (negativePeriod.mp h.1) h.2.2,
        fun z => h.2.1 (positivePeriod.mpr ((plus_period _ _).mpr z))⟩
  have small : p < m := by
    have pz : (3 : ℤ) ≤ p := by exact_mod_cast p3
    have mz : (1 : ℤ) < m := by exact_mod_cast hm
    have hz : (p : ℤ) < m := by
      rcases last with h | h
      · have := Int.le_of_dvd (by omega : 0 < (m : ℤ)-1) h.1
        nlinarith [sq_nonneg ((p : ℤ)-2)]
      · have := Int.le_of_dvd (by omega : 0 < (m : ℤ)+1) h.1
        nlinarith [sq_nonneg ((p : ℤ)-2)]
    exact_mod_cast hz
  let s := m.primeFactors.filter fun q => q-1 ∣ n-1
  have spos : s ∈ m.primeFactors.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  let recover (m : ℕ) (s : Finset ℕ) := ((((∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)) : ℤ) : ZMod m)⁻¹).val
  have recov : recover m s = p := by
    apply reconstruct square small
    intro q hq
    have eqn : (p : ℤ)*((m/q : ℕ) : ℤ) = ((n/q : ℕ) : ℤ) := by
      exact_mod_cast ((Nat.mul_div_assoc p (Nat.dvd_of_mem_primeFactors hq)).symm.trans
        (congrArg (fun x => x / q) prod))
    rw [eqn]
    rcases cond q (inclusion hq) with h | h
    · simpa [s, hq,h.1] using h.2.2
    · simpa [s, hq,h.2.1] using h.2.2
  have good : (recover m s).Prime ∧ (∀ q ∈ m.primeFactors, q < recover m s) ∧
      ((recover m s*m) % 4 = 3 → ((recover m s*m).primeFactors.filter (fun q => q%4=3)).card%4 = 1) ∧
      ∀ q ∈ m.primeFactors, if q ∈ s then
        (q-1) ∣ (recover m s*m-1) ∧ ¬(q+1) ∣ (recover m s*m-1)
      else (q+1) ∣ (recover m s*m-1) ∧ ¬(q-1) ∣ (recover m s*m-1) := by
    rw [recov,prod]
    refine ⟨pp, below, fun h3 => SignedGiuga.support_mod_four sq h3 (fun q hq => ?_), ?_⟩
    · rcases cond q hq with h | h
      · exact Or.inl h.2.2
      · exact Or.inr ⟨h.1,h.2.2⟩
    · intro q hq
      rcases cond q (inclusion hq) with h | h
      · simpa [s,hq,h.1] using h.2.1
      · simpa [s,hq,h.2.1] using h.1
  have shortRule : (recover m s * m).primeFactors.card ≤ 650 →
      Odd (recover m s * m).primeFactors.card ∧
        ((recover m s * m)%4=3 → (recover m s * m).primeFactors.card%4=1) ∧
        ((recover m s : ℕ):ℤ)*(∑ q ∈ m.primeFactors,
          (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ)) +
          (if recover m s-1 ∣ recover m s*m-1 then (1:ℤ) else -1)*m=1 ∧
        ((recover m s : ℕ):ℤ)-(if recover m s-1 ∣ recover m s*m-1 then (1:ℤ) else -1) ∣
          ∑ q ∈ m.primeFactors, (if q ∈ s then (1 : ℤ) else -1) * ((m/q : ℕ) : ℤ) := by
    rw [recov,prod]
    intro short
    obtain ⟨identity,parity⟩ := ChebyshevSupport.exact_and_odd hn sq odd hc short cond
    have filterEq := ChebyshevSupport.split_identity pp (by omega) prod sq s
      (fun q hq => by simp [s,hq]) identity
    have four (r : n%4=3) := ChebyshevSupport.support_mod_four_of_exact hn odd r
      (fun q hq => (cond q hq).imp And.left And.left) identity
    refine ⟨parity,four,filterEq,?_⟩
    have pnz : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
    rcases cond p hpm with pos|neg
    · simp only [if_pos pos.1,one_mul] at filterEq ⊢
      exact (ChebyshevSupport.signed_period pnz).1 filterEq
        (positive_lift (positivePeriod.mp pos.1) pos.2.2)
    · simp only [if_neg neg.2.1,neg_one_mul,← sub_eq_add_neg,sub_neg_eq_add] at filterEq ⊢
      exact (ChebyshevSupport.signed_period pnz).2 filterEq
        (negative_lift (negativePeriod.mp neg.1) neg.2.2)
  rcases last with h | h
  · exact h₁ m hm square om cm s spos good shortRule (by rw [← recov] at h; exact h)
  · exact h₂ m hm square om cm s spos good shortRule (by rw [← recov] at h; exact h)

end OMA.R_mse_2615963_R3_H2_R3
