import ReflectedGaussianFibers

namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

noncomputable def twistWeight (b:ℕ) (z:GaussianInt) : ℤ :=
  if normalized z then jacobiSym z.norm b else 0

theorem weight_of_residue {b:ℕ} {z w:GaussianInt} (e:residue (4*b) z = residue (4*b) w) :
    twistWeight b z = twistWeight b w := by
  obtain ⟨re_,im_⟩:=Prod.mk.inj e
  have a: z.re ≡ w.re [ZMOD (4*b:ℕ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp re_
  have d: z.im ≡ w.im [ZMOD (4*b:ℕ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp im_
  have a4 : z.re ≡ w.re [ZMOD 4] := Int.ModEq.of_dvd ⟨b,by push_cast;ring⟩ a
  have d2 : z.im ≡ w.im [ZMOD 2] := Int.ModEq.of_dvd ⟨2*(b:ℤ),by push_cast;ring⟩ d
  have normEq : normalized z ↔ normalized w := by
    unfold normalized
    change z.re%4=w.re%4 at a4
    change z.im%2=w.im%2 at d2
    rw [a4,d2]
  have div : (b:ℤ) ∣ ((4*b:ℕ):ℤ) := ⟨4,by push_cast;ring⟩
  have m : z.norm ≡ w.norm [ZMOD b] := by
    rw [norm_squares,norm_squares]
    exact ((Int.ModEq.of_dvd div a).pow 2).add ((Int.ModEq.of_dvd div d).pow 2)
  simp only [twistWeight,normEq,jacobiSym.mod_left' m]

def representative {L:ℕ} (r:Residues L) : GaussianInt := ⟨(r.1.val:ℤ),(r.2.val:ℤ)⟩

theorem residue_rep {L:ℕ} [NeZero L] (r:Residues L) : residue L (representative r)=r := by
  simp [residue,representative]

theorem weighted_fibers {b:ℕ} [NeZero (4*b)] (N:ℕ) :
    ∑ z ∈ disk N,jacobiSym z.norm b*z.re =
      ∑ r:Residues (4*b),twistWeight b (representative r) *
        (halfMass r N-halfMass (mirror r) N) := by
  classical
  calc
    _ = ∑ z ∈ wholeDisk N,twistWeight b z*z.re := by
      rw [←wholeDisk_normalized, sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases h:normalized z <;> simp [twistWeight,h]
    _ = ∑ r:Residues (4*b),∑ z ∈ fiber r N,twistWeight b z*z.re :=
      (sum_fiberwise (wholeDisk N) (residue (4*b)) (fun z=>twistWeight b z*z.re)).symm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [←reflected_sum,mul_sum]
      apply sum_congr rfl
      intro z Z
      rw [weight_of_residue ((mem_fiber.mp Z).2.trans (residue_rep r).symm)]

#print axioms weight_of_residue
#print axioms weighted_fibers
end PowerfulEuclid.CoefficientGrowth.GaussianShells
