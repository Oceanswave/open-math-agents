import EightSemiprimeAreas
import PrimeNineModSixteen
import TunnellParameterCensus
namespace PowerfulEuclid.CongruentFilter

private def primeCertificate (k:ℕ):Bool:=decide (k=41 ∨ k=73 ∨ k=89 ∨ 100<k ∧ k<10000 ∧ k.Coprime (Nat.factorial 100))

private theorem cert_prime {k:ℕ} (h:primeCertificate k=true):k.Prime:=by
  rcases (of_decide_eq_true h) with rfl|rfl|rfl|⟨lo,hi,co⟩
  · norm_num1
  · norm_num1
  · norm_num1
  by_contra bad
  have sq:=Nat.minFac_sq_le_self (by omega : 0<k) bad
  have pr:=Nat.minFac_prime (show k≠1 by omega)
  have small:k.minFac≤100:=by nlinarith only [sq,hi]
  have div:=Nat.dvd_factorial pr.pos small
  have g:=Nat.dvd_gcd (Nat.minFac_dvd k) div
  rw [show k.gcd (Nat.factorial 100)=1 from co,Nat.dvd_one] at g
  exact pr.ne_one g


def remainingAreas:List ℕ:=[241, 353, 401, 449, 769, 977, 1009, 1201, 1249, 1361, 1489, 1553, 1601, 1649, 1697, 2017, 2081, 2113, 2161, 2273, 2593, 2609, 2689, 3041, 3089, 3169, 3217, 3281, 3313, 3361, 3617, 3761, 3793, 3889, 4049, 4241, 4273, 4337, 4513, 4657, 4673, 4801, 5009, 5153, 5233, 5297, 5393, 5441, 5521, 5569, 5857, 5953, 6001, 6113, 6257, 6337, 6529, 6689, 6737, 6833, 6953, 6961, 6977, 7121, 7297, 7393, 7457, 7649, 7681, 7793, 7841, 7873, 7937, 8161, 8209, 8273, 8353, 8369, 8513, 8609, 8641, 8689, 8849, 8929, 9041, 9137, 9377, 9473, 9521, 9601, 9673, 9697]
private def eightSolved:List ℕ:=[697, 1241, 3961, 3977, 5321, 7913, 8249, 8857]
private theorem solved {b:ℕ} (mem:b∈eightSolved):¬represented b:=by
  simp only [eightSolved,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noSemiprime697
  · exact noSemiprime1241
  · exact noSemiprime3961
  · exact noSemiprime3977
  · exact noSemiprime5321
  · exact noSemiprime7913
  · exact noSemiprime8249
  · exact noSemiprime8857

set_option maxRecDepth 16000 in
private theorem classify:candidates.all (fun b=>remainingAreas.contains b || eightSolved.contains b ||
    (primeCertificate b && b%16==9))=true:=by decide +kernel

set_option maxRecDepth 16000 in
private theorem retained:remainingAreas.all (fun b=>candidates.contains b)=true:=by decide +kernel

theorem remaining_areas_count:remainingAreas.length=92:=by decide

theorem even_tunnell_iff_remaining:OMA.R_mo_191889_R1_H1_R1.H1 ↔ ∀ b∈remainingAreas,¬represented b:=by
  rw [even_tunnell_iff]
  constructor
  · exact fun all_ b hb=>all_ b (List.contains_iff_mem.mp (List.all_eq_true.mp retained b hb))
  · intro open_ b hb
    have c:=List.all_eq_true.mp classify b hb
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at c
    rcases c with (rest|eight)|⟨pr,nine⟩
    · exact open_ b rest
    · exact solved eight
    · exact prime_nine_mod_sixteen (cert_prime pr) nine

#print axioms remaining_areas_count
#print axioms even_tunnell_iff_remaining
end PowerfulEuclid.CongruentFilter
