import PrimitiveTriangleQuartic
import OMAReductions.R_mo_191889_R1_H1_R1

open private OMA.R_mo_191889_R1_H1_R1.signed_balance
  OMA.R_mo_191889_R1_H1_R1.mod_eight from OMAReductions.R_mo_191889_R1_H1_R1
open OMA.R_mo_191889_R1_H1_R1

namespace PowerfulEuclid.CongruentFilter

def candidates : List ℕ := [41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,
  617,697,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,
  1241,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1649,1657,1697,1721,1753,
  1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,
  2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,
  3089,3169,3209,3217,3257,3281,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,
  3793,3833,3881,3889,3929,3961,3977,4049,4057,4073,4153,4201,4217,4241,4273,4297,
  4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,
  5113,5153,5209,5233,5273,5297,5321,5393,5417,5441,5449,5521,5569,5641,5657,5689,
  5737,5801,5849,5857,5881,5897,5953,6001,6073,6089,6113,6121,6217,6257,6329,6337,
  6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6953,6961,6977,
  7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,
  7649,7673,7681,7753,7793,7817,7841,7873,7913,7937,7993,8009,8089,8161,8209,8233,
  8249,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,
  8849,8857,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,
  9497,9521,9601,9673,9689,9697,9721,9769,9817,9833,9929]

def eligible (b : ℕ) := 1<b ∧ Squarefree b ∧ (∀ p ∈ b.primeFactors, p%8=1) ∧
  b ∉ ({4721,4777,6497,6577,9881}:Finset ℕ) ∧
  b ∉ ({1513,2329,2993,4369,4633,7081,7361,7769,8633,9809}:Finset ℕ)

instance (b : ℕ) : Decidable (eligible b) := by unfold eligible; infer_instance

def mask : ℕ := 0x59000000404400400c01c009800090a300047c00880081a224525000460400844000020c11434141120000800404110830810c0240154806000002c0201001000211104811204009101308048100411e2640002401046081080c11401810804821c1010401400f100183500844068641429102000cc012018a16020411340cc300008a204112044183002080516100001905410060062509087004

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem exact_candidates : ((List.range 1250).map (fun k => 8*k+1)).filter
    (fun b => decide (eligible b) && !mask.testBit (b/8)) = candidates := by decide +kernel

theorem candidate_iff {b : ℕ} : b ∈ candidates ↔ b ≤ 10000 ∧ eligible b ∧ mask.testBit (b/8)=false := by
  rw [←exact_candidates,List.mem_filter]
  constructor
  · rintro ⟨hb,h⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
    have bound := List.mem_range.mp hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨by omega,h⟩
  · rintro ⟨hi,el,bit⟩
    have eight := OMA.R_mo_191889_R1_H1_R1.mod_eight el.2.1 el.2.2.1
    refine ⟨List.mem_map.mpr ⟨b/8,List.mem_range.mpr (by omega),by omega⟩,?_⟩
    simp [el,bit]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem candidate_counts : candidates.length=251 ∧ (candidates.filter (fun b=>b.minFac==b)).length=238 ∧
    candidates.Nodup := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [←exact_candidates]
  apply List.Nodup.filter
  exact List.Nodup.map (by intro a b e; change 8*a+1=8*b+1 at e; omega) List.nodup_range

theorem even_tunnell_iff : H1 ↔ ∀ b ∈ candidates, ¬represented b := by
  constructor
  · intro hh b hm rep
    obtain ⟨hi,el,bit⟩ := candidate_iff.mp hm
    obtain ⟨lo,sf,res,ne,ne'⟩ := el
    have eight := OMA.R_mo_191889_R1_H1_R1.mod_eight sf res
    have h := hh b lo hi sf res ne ne' ((integral_parameter (by omega)).mpr rep)
    have e := OMA.R_mo_191889_R1_H1_R1.signed_balance hi eight
    change mask.testBit (b/8)=_ at e
    rw [bit,decide_eq_true h] at e
    contradiction
  · intro ex b lo hi sf res ne ne' tri
    have eight := OMA.R_mo_191889_R1_H1_R1.mod_eight sf res
    have e := OMA.R_mo_191889_R1_H1_R1.signed_balance hi eight
    change mask.testBit (b/8)=_ at e
    apply of_decide_eq_true
    rw [←e]
    cases bit : mask.testBit (b/8) with
    | true => rfl
    | false =>
      exact False.elim (ex b (candidate_iff.mpr ⟨hi,⟨lo,sf,res,ne,ne'⟩,bit⟩)
        ((integral_parameter (by omega)).mp tri))

#print axioms exact_candidates
#print axioms candidate_iff
#print axioms candidate_counts
#print axioms even_tunnell_iff
end PowerfulEuclid.CongruentFilter

