import PollockBound

/-!
# The 241 integers requiring five tetrahedral summands through 25,000,000

For each n in the interval the least number of summands is five exactly when n
is in the Salzer–Levine table. Its 241 entries run from 17 to 343867.
The calculation proves both inclusion and exclusion. Every summand in a
representation below 343868 has index at most 128. This bounds the search
for the converse, which an existence-only certificate cannot establish.

The finite table was independently generated from binomial coefficients and checked
entry by entry against https://oeis.org/A000797/b000797.txt.
The underlying computation reproduces known numerical results. See Chou and Deng,
https://doi.org/10.1090/S0025-5718-97-00818-1.

To reproduce, run the project checker on proofs/oeis-a356037.R2.H1.lean to
stage its parent reduction in the pinned formal-conjectures checkout. In that
checkout, copy this proof's dependency proofs/oeis-a356037.R2.H1.lean from
the submission repository to PollockBound.lean. Compile it with
`lake env lean -o .lake/build/lib/lean/PollockBound.olean PollockBound.lean`.
Then copy this file to PollockExact.lean and run `lake env lean PollockExact.lean`.
-/
namespace PollockCertificate
open Finset

theorem shifted_mem {bits j n : ℕ} (hit : bits.testBit n = true) :
    ∀ k, j < k → (addLayer bits k).testBit (tetra j+n) = true := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hj
    rw [addLayer,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with prev | rfl
    · exact Or.inl (ih prev)
    · right
      simpa [Nat.testBit_shiftLeft] using hit

def uniform (bound : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => addLayer (uniform bound d) bound

theorem complete {bound d : ℕ} (v : Fin d → ℕ) (hv : ∀ i, v i < bound) :
    (uniform bound d).testBit (∑ i, (v i).choose 3) = true := by
  induction d with
  | zero => simp [uniform]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simpa [uniform,tetra_eq] using shifted_mem (j := v 0)
      (ih (fun i => v i.succ) (fun i => hv i.succ)) bound (hv 0)

theorem uniform_sound (bound d : ℕ) : ∀ i, (uniform bound d).testBit i = true → Repr d i := by
  induction d with
  | zero => exact zero_sound
  | succ d ih => exact layer_sound ih bound

theorem small_four_iff {n : ℕ} (hn : n < 343868) :
    Repr 4 n ↔ (uniform 129 4).testBit n = true := by
  refine ⟨?_,uniform_sound 129 4 n⟩
  rintro ⟨v,rfl⟩
  apply complete
  intro i
  by_contra! large
  have hi : (v i).choose 3 ≤ ∑ j, (v j).choose 3 :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((v j).choose 3)) (Finset.mem_univ i)
  have mono := Nat.choose_le_choose 3 large
  have val : Nat.choose 129 3 = 349504 := by rw [← tetra_eq]; decide
  omega

def maskOf : List ℕ → ℕ
  | [] => 0
  | i :: rest => (1 <<< i) ||| maskOf rest

theorem mem_mask (l : List ℕ) (i : ℕ) :
    (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons j l ih =>
    rw [maskOf,Nat.testBit_or,Bool.or_eq_true,List.mem_cons,ih]
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
    refine or_congr ?_ Iff.rfl
    constructor
    · rintro ⟨h,g⟩; omega
    · rintro rfl; simp

/-- The four-summand exceptions from Salzer and Levine's table (OEIS A000797). -/
def exceptions : List ℕ := [
  17, 27, 33, 52, 73, 82, 83, 103, 107, 137, 153, 162,
  217, 219, 227, 237, 247, 258, 268, 271, 282, 283, 302, 303,
  313, 358, 383, 432, 437, 443, 447, 502, 548, 557, 558, 647,
  662, 667, 709, 713, 718, 722, 842, 863, 898, 953, 1007, 1117,
  1118, 1153, 1227, 1233, 1243, 1314, 1382, 1402, 1468, 1478, 1513, 1523,
  1578, 1612, 1622, 1658, 1678, 1693, 1731, 1738, 1742, 1758, 1767, 1803,
  1858, 1907, 1923, 1933, 2037, 2053, 2172, 2198, 2217, 2218, 2251, 2253,
  2327, 2372, 2382, 2417, 2437, 2457, 2537, 2538, 2578, 2687, 2818, 2858,
  2898, 2973, 3138, 3142, 3183, 3218, 3263, 3463, 3512, 3887, 4003, 4307,
  4317, 4563, 4832, 4923, 5013, 5142, 5238, 5283, 5483, 5508, 5538, 5563,
  5618, 5647, 5707, 6022, 6057, 6067, 6186, 6213, 6263, 6343, 6462, 6863,
  7067, 7278, 7377, 7387, 7423, 7497, 7542, 7662, 7793, 7873, 8223, 8307,
  8322, 8973, 9063, 9488, 9687, 9753, 9772, 9973, 10397, 10467, 10532, 10633,
  10852, 11237, 11302, 11737, 11962, 12247, 12547, 12722, 12777, 12843, 12858, 13127,
  13393, 13822, 14492, 15122, 15483, 15867, 16097, 16538, 16637, 16742, 17253, 17683,
  17813, 17893, 18573, 18782, 19168, 19277, 20918, 21523, 22618, 22657, 23677, 24237,
  24317, 24338, 25447, 25723, 26007, 27858, 28617, 28847, 29157, 29487, 29938, 30298,
  31973, 33183, 36262, 36913, 37798, 38453, 38707, 38807, 39693, 39913, 41278, 41322,
  41433, 44833, 47627, 48043, 56467, 56842, 58613, 59077, 62158, 64752, 65253, 65567,
  71157, 74687, 78003, 78787, 83603, 84023, 85993, 91128, 106277, 113062, 134038, 148437,
  343867]

set_option maxRecDepth 5000 in
theorem exceptions_mask :
    ((uniform 129 4 % 2^343868) ^^^ (2^343868-1)) = maskOf exceptions := by decide +kernel

set_option maxRecDepth 1000 in
theorem exception_data : exceptions.toFinset.card = 241 ∧ (∀ i ∈ exceptions, i < 343868) ∧
    343867 ∈ exceptions := by decide +kernel

theorem exact_four_exceptions {n : ℕ} (hn : n ≤ 25000000) :
    ¬ Repr 4 n ↔ n ∈ exceptions := by
  by_cases h : n < 343868
  · rw [small_four_iff h, ← mem_mask exceptions n, ← exceptions_mask]
    simp only [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.true_and]
    cases (uniform 129 4).testBit n <;> decide
  · have yes := four_in_band (by omega : 343868 ≤ n) hn
    have no := fun (hm : n ∈ exceptions) => h (exception_data.2.1 n hm)
    exact ⟨fun neg => (neg yes).elim, fun mem => (no mem).elim⟩

theorem exactly_241_need_five :
    Set.ncard {n : ℕ | n ≤ 25000000 ∧ Repr 5 n ∧ ¬ Repr 4 n} = 241 := by
  have equality : {n : ℕ | n ≤ 25000000 ∧ Repr 5 n ∧ ¬ Repr 4 n} =
      (exceptions.toFinset : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset]
    constructor
    · rintro ⟨hn,_,no⟩
      exact (exact_four_exceptions hn).mp no
    · intro hm
      have small := exception_data.2.1 n hm
      exact ⟨by omega, small_five small, (exact_four_exceptions (by omega)).mpr hm⟩
  rw [equality,Set.ncard_coe_finset,exception_data.1]

theorem repr_mono {n a b : ℕ} (h : Repr a n) (le : a ≤ b) : Repr b n := by
  induction b, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih => simpa [tetra] using extend ih 0

theorem minimum_five_iff {n : ℕ} (hn : n ≤ 25000000) :
    IsLeast {d : ℕ | Repr d n} 5 ↔ n ∈ exceptions := by
  constructor
  · intro h
    apply (exact_four_exceptions hn).mp
    intro four
    have := h.2 (show 4 ∈ {d : ℕ | Repr d n} from four)
    omega
  · intro mem
    have small := exception_data.2.1 n mem
    refine ⟨small_five small, ?_⟩
    intro k hk
    by_contra! short
    exact ((exact_four_exceptions hn).mpr mem) (repr_mono hk (by omega))

#print axioms minimum_five_iff
#print axioms exactly_241_need_five
end PollockCertificate
