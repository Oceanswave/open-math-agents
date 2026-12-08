import DenominatorGroup00
import DenominatorGroup01
import DenominatorGroup02
import DenominatorGroup03
import DenominatorGroup04
import DenominatorGroup05
import DenominatorGroup06
import DenominatorGroup07
import DenominatorGroup08
import DenominatorGroup09
import DenominatorGroup10
import DenominatorGroup11
import DenominatorGroup12
import DenominatorGroup13
import DenominatorGroup14
import DenominatorGroup15
import DenominatorGroup16
import DenominatorGroup17
import DenominatorGroup18
import DenominatorGroup19
import DenominatorGroup20
import DenominatorGroup21
import DenominatorGroup22
import DenominatorGroup23
import DenominatorGroup24
import DenominatorGroup25
import DenominatorGroup26
import DenominatorGroup27
import DenominatorGroup28
import DenominatorGroup29
import DenominatorGroup30
import DenominatorGroup31
import TwoIsogenyQuartics
import TunnellParameterCensus
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
theorem clear_all_denominators:∀b∈candidates,denominatorClear b 256=true:=by
  intro b hm
  have eq:candidates=([[41,73,89,137,233,241,281,313],[353,401,409,449,457,521,569,601],[617,697,761,769,809,857,937,953],[977,1009,1033,1049,1097,1129,1193,1201],[1241,1249,1289,1321,1361,1433,1481,1489],[1553,1601,1609,1649,1657,1697,1721,1753],[1801,1913,1993,2017,2081,2089,2113,2137],[2153,2161,2273,2281,2297,2377,2393,2441],[2473,2521,2593,2609,2617,2633,2689,2713],[2729,2777,2857,2953,2969,3001,3041,3049],[3089,3169,3209,3217,3257,3281,3313,3361],[3433,3449,3529,3593,3617,3673,3761,3769],[3793,3833,3881,3889,3929,3961,3977,4049],[4057,4073,4153,4201,4217,4241,4273,4297],[4337,4409,4441,4457,4513,4649,4657,4673],[4729,4793,4801,4889,4937,4969,5009,5081],[5113,5153,5209,5233,5273,5297,5321,5393],[5417,5441,5449,5521,5569,5641,5657,5689],[5737,5801,5849,5857,5881,5897,5953,6001],[6073,6089,6113,6121,6217,6257,6329,6337],[6361,6473,6521,6529,6553,6569,6689,6737],[6761,6793,6833,6841,6857,6953,6961,6977],[7001,7121,7129,7177,7193,7297,7321,7369],[7393,7417,7433,7457,7481,7529,7561,7577],[7649,7673,7681,7753,7793,7817,7841,7873],[7913,7937,7993,8009,8089,8161,8209,8233],[8249,8273,8297,8329,8353,8369,8377,8513],[8521,8537,8609,8641,8681,8689,8713,8761],[8849,8857,8929,8969,9001,9041,9049,9137],[9161,9209,9241,9257,9337,9377,9433,9473],[9497,9521,9601,9673,9689,9697,9721,9769],[9817,9833,9929]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq] at hm
  obtain ⟨g,known,inside⟩:=List.mem_flatten.mp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denGroup00 b inside
  · exact denGroup01 b inside
  · exact denGroup02 b inside
  · exact denGroup03 b inside
  · exact denGroup04 b inside
  · exact denGroup05 b inside
  · exact denGroup06 b inside
  · exact denGroup07 b inside
  · exact denGroup08 b inside
  · exact denGroup09 b inside
  · exact denGroup10 b inside
  · exact denGroup11 b inside
  · exact denGroup12 b inside
  · exact denGroup13 b inside
  · exact denGroup14 b inside
  · exact denGroup15 b inside
  · exact denGroup16 b inside
  · exact denGroup17 b inside
  · exact denGroup18 b inside
  · exact denGroup19 b inside
  · exact denGroup20 b inside
  · exact denGroup21 b inside
  · exact denGroup22 b inside
  · exact denGroup23 b inside
  · exact denGroup24 b inside
  · exact denGroup25 b inside
  · exact denGroup26 b inside
  · exact denGroup27 b inside
  · exact denGroup28 b inside
  · exact denGroup29 b inside
  · exact denGroup30 b inside
  · exact denGroup31 b inside
theorem coefficients_good:∀b∈candidates,0<b ∧ Squarefree (2*b) ∧ b%2=1:=by decide +kernel

theorem all_progression_denominators {b:ℕ} (hm:b∈candidates) {x y z w:ℕ}
    (xp:0<x) (zp:0<z) (co:y.Coprime x) (lo:z^2+2*b*x^2=y^2) (hi:y^2+2*b*x^2=w^2):
    512<x ∧ x%2=0 ∧ y%2=1 ∧ z%2=1 ∧ w%2=1:=by
  obtain ⟨bp,sf,odd⟩:=coefficients_good b hm
  exact ⟨denominator_lower_bound bp sf odd xp zp co lo hi (clear_all_denominators b hm),progression_parity odd co lo hi⟩

theorem ordered_cover_height {b:ℕ} (hm:b∈candidates) {e f r s:ℕ} (ef:e*f=2*b)
    (rp:0<r) (sp:0<s) (sq:IsSquare (outerValue e f r s)):256<r*s:=by
  have bp:0<b:=(coefficients_good b hm).1
  have ep:0<e:=by
    by_contra! non
    have zero:e=0:=by omega
    rw [zero,zero_mul] at ef;omega
  have ok:=List.all_eq_true.mp (clear_all_denominators b hm) e (cover_divisors_mem bp ef)
  change coverPairsClear e (2*b/e) 256=true at ok
  rw [←ef,Nat.mul_div_cancel_left _ ep] at ok
  by_contra! small
  exact clear_pairs_sound rp sp small ok sq

theorem high_cover_equivalence:OMA.R_mo_191889_R1_H1_R1.H1 ↔ ∀b∈candidates,∀e f r s:ℕ,
    e*f=2*b → e≤f → 0<r → 0<s → 256<r*s → ¬IsSquare (outerValue e f r s):=by
  rw [even_tunnell_iff]
  constructor
  · intro no b hm e f r s ef order rp sp _ hit
    obtain ⟨bp,sf,odd⟩:=coefficients_good b hm
    exact no b hm ((small_factor_equivalence bp sf odd).mpr ⟨e,f,r,s,ef,order,rp,sp,hit⟩)
  · intro high b hm rep
    obtain ⟨bp,sf,odd⟩:=coefficients_good b hm
    obtain ⟨e,f,r,s,ef,order,rp,sp,sq⟩:=(small_factor_equivalence bp sf odd).mp rep
    exact high b hm e f r s ef order rp sp (ordered_cover_height hm ef rp sp sq) sq

#print axioms clear_all_denominators
#print axioms all_progression_denominators
#print axioms ordered_cover_height
#print axioms high_cover_equivalence
end PowerfulEuclid.CongruentFilter
