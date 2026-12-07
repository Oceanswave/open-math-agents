import PickFour
namespace PowerfulEuclid.Four
open PowerfulEuclid.Five

def plausible (p : ℕ) := decide (2≤p ∧ p%8=1) && (List.range 82).all fun d =>
  decide (2≤d → d<p → p%d≠0)

theorem plausible_of_prime {p : ℕ} (hp : Good p) : plausible p=true := by
  apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hp.1.two_le,hp.2⟩,?_⟩
  apply List.all_eq_true.mpr
  intro d _; apply decide_eq_true;intro nontrivial small divides
  have dv := Nat.dvd_of_mod_eq_zero divides
  rcases (Nat.dvd_prime hp.1).mp dv with one|same <;> omega
def numbers : List ℕ := [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769, 809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489, 1553, 1601, 1609, 1657, 1697, 1721, 1753, 1777, 1801, 1873, 1889, 1913, 1993, 2017, 2081, 2089, 2113, 2129, 2137, 2153, 2161, 2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473, 2521, 2593, 2609, 2617, 2633, 2657, 2689, 2713, 2729, 2753, 2777, 2801, 2833, 2857, 2897, 2953, 2969, 3001, 3041, 3049, 3089, 3121, 3137, 3169, 3209, 3217, 3257, 3313, 3329, 3361, 3433, 3449, 3457, 3529, 3593, 3617, 3673, 3697, 3761, 3769, 3793, 3833, 3881, 3889, 3929, 4001, 4049, 4057, 4073, 4129, 4153, 4177, 4201, 4217, 4241, 4273, 4289, 4297, 4337, 4409, 4441, 4457, 4481, 4513, 4561, 4649, 4657, 4673, 4721, 4729, 4793, 4801, 4817, 4889, 4937, 4969, 4993, 5009, 5081, 5113, 5153, 5209, 5233, 5273, 5281, 5297, 5393, 5417, 5441, 5449, 5521, 5569, 5641, 5657, 5689, 5737, 5801, 5849, 5857, 5881, 5897, 5953, 6073, 6089, 6113, 6121, 6217, 6257, 6329, 6337, 6353, 6361, 6449, 6473, 6481, 6521, 6529, 6553, 6569]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private def sieve : (List.range 6570).filter plausible=numbers := by decide +kernel
theorem in_numbers {p : ℕ} (good : Good p) (small : p≤6569) : p∈numbers := by
  rw [←sieve,List.mem_filter]
  exact ⟨List.mem_range.mpr (by omega),plausible_of_prime good⟩

def fixed (a : ℕ) (xs : List ℕ) : List ℕ := xs.flatMap fun b =>
  if a≥b || a*b^3>30071232849 then [] else xs.filterMap fun c =>
    let D:=a*b*c
    if b<c ∧ D*c≤30071232849 ∧ 2*1325648472^2<D^3 then some D else none
def large := (numbers.filter (fun a => decide (a^4≤30071232849))).flatMap fun a => fixed a numbers

theorem enumerated {a b c : ℕ} (ha : Good a) (hb : Good b) (hc : Good c)
    (ab : a<b) (bc : b<c) (small : c≤6569) (cap : a*b*c*c≤30071232849)
    (big : 2*1325648472^2<(a*b*c)^3) : a*b*c∈large := by
  have mono (v w x y : ℕ) (V : v≤a) (W : w≤b) (X : x≤c) (Y : y≤c) :
      v*w*x*y≤30071232849 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul V W) X) Y).trans cap
  have aa : a^4≤30071232849 := by simpa only [pow_succ,pow_zero,one_mul] using mono a a a a le_rfl ab.le (ab.trans bc).le (ab.trans bc).le
  have bb : a*b^3≤30071232849 := by simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using mono a b b b le_rfl le_rfl bc.le bc.le
  apply List.mem_flatMap.mpr;refine ⟨a,List.mem_filter.mpr ⟨in_numbers ha (by omega),decide_eq_true aa⟩,?_⟩
  apply List.mem_flatMap.mpr;refine ⟨b,in_numbers hb (by omega),?_⟩
  simp only [not_le.mpr ab,not_lt_of_ge bb,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  exact List.mem_filterMap.mpr ⟨c,in_numbers hc small,by simp only [if_pos (And.intro bc (And.intro cap big))]⟩
end PowerfulEuclid.Four
