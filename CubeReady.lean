import CubeBox
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three PowerfulCRT
structure Row where
  a : CertifiedRoot
  b : CertifiedRoot
  c : CertifiedRoot

def Row.triple (r : Row) : Triple := ⟨r.a.v,r.b.v,r.c.v,[]⟩
def Row.D (r : Row) := r.triple.d
def Row.test (r : Row) : Bool :=
  let z:=r.triple
  decide ((z.a.p^3).Coprime (z.b.p^3) ∧ (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ H < z.d^3 ∧ 50000 ≤ z.d) &&
    !(z.rs.any (checkSlope z.d (searchTree z.d)))

theorem Row.sound (r : Row) (ok : r.test=true) : Goal r.D := by
  obtain ⟨info,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ab,ac,large,lower⟩ := of_decide_eq_true info
  let z:=r.triple
  have pos (t : CertifiedRoot) : 0 < t.v.p^3 :=
    pow_pos ((of_decide_eq_true (p:=t.v.p.Prime ∧ t.v.p≠2 ∧ t.v.p^3∣t.v.lift^4+1) t.correct).1.pos) _
  have vis := compose_cover (mul_pos (pos r.a) (pos r.b)) (pos r.c) ac
    (compose_cover (pos r.a) (pos r.b) ab (r.a.v.cover r.a.correct) (r.b.v.cover r.b.correct)) (r.c.v.cover r.c.correct)
  have all : Covers (z.d^3) z.rs := by simpa only [z,Row.triple,Triple.d,mul_pow,Triple.rs] using vis
  exact certify large lower all (by simpa [z,Row.D] using test)
theorem listed {rs : List Row} (ok : rs.all Row.test=true) : ∀ d ∈ rs.map Row.D,Goal d := by
  intro d h;obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
  exact r.sound (List.all_eq_true.mp ok r mem)
end PowerfulEuclid.Cube

