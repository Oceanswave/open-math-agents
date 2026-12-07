import FastPrimeModulus
import SiftBox
namespace PowerfulEuclid.Cube.Sieve
open PowerfulEuclid.Three PowerfulCRT
def test (r : Row) : Bool :=
  let z:=r.triple
  decide ((z.a.p^3).Coprime (z.b.p^3) ∧ (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ H < z.d^3 ∧ 50500 ≤ z.d) &&
    !(z.rs.any (checkSlope modulus z.d (searchTree z.d)))

theorem sound (r : Row) (ok : test r=true) : Goal r.D := by
  obtain ⟨info,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ab,ac,large,lower⟩ := of_decide_eq_true info
  let z:=r.triple
  have pos (t : CertifiedRoot) : 0 < t.v.p^3 :=
    pow_pos ((of_decide_eq_true (p:=t.v.p.Prime ∧ t.v.p≠2 ∧ t.v.p^3∣t.v.lift^4+1) t.correct).1.pos) _
  have vis := compose_cover (mul_pos (pos r.a) (pos r.b)) (pos r.c) ac
    (compose_cover (pos r.a) (pos r.b) ab (r.a.v.cover r.a.correct) (r.b.v.cover r.b.correct)) (r.c.v.cover r.c.correct)
  have all : Covers (z.d^3) z.rs := by simpa only [z,Row.triple,Triple.d,mul_pow,Triple.rs] using vis
  exact certify safe (fun _ hp hm hi => included hp hm hi) large lower all (by simpa [z,Row.D] using test)
theorem listed {rs : List Row} (ok : rs.all test=true) : ∀ d ∈ rs.map Row.D,Goal d := by
  intro d h;obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
  exact sound r (List.all_eq_true.mp ok r mem)
end PowerfulEuclid.Cube.Sieve

