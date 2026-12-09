import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Decompose the signed disk exactly using the vertical reflection involution and Jacobi congruence. Credit: @Oceanswave. -/
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

def normalized (z:GaussianInt):Prop:=z.re%4=1 ∧ z.im%2=0
instance (z:GaussianInt):Decidable (normalized z):=by unfold normalized;infer_instance

noncomputable def shell (n:ℕ):Finset GaussianInt:=
  (((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).image
    (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm=n ∧ normalized z)

theorem norm_squares (z:GaussianInt):z.norm=z.re^2+z.im^2:=by simp [Zsqrtd.norm,pow_two]

theorem mem_shell {n:ℕ} {z:GaussianInt}:z∈shell n ↔ z.norm=n ∧ normalized z:=by
  rw [shell,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨e,_⟩
  rw [norm_squares] at e
  have box (a b:ℤ) (E:a^2+b^2=n):a∈Icc (-(n:ℤ)) (n:ℤ):=by
    apply mem_Icc.mpr
    have p:=Int.le_self_sq a
    have q:=Int.le_self_sq (-a)
    constructor <;> nlinarith only [p,q,E,sq_nonneg b]
  exact mem_image.mpr ⟨(z.re,z.im),mem_product.mpr ⟨box z.re z.im e,box z.im z.re (by linarith only [e])⟩,rfl⟩

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

noncomputable def disk (N:ℕ):Finset GaussianInt:=(range (N+1)).biUnion shell

theorem mem_disk {z:GaussianInt} {N:ℕ}:z∈disk N ↔ z.norm ≤ (N:ℤ) ∧ normalized z:=by
  rw [disk,mem_biUnion]
  constructor
  · rintro ⟨i,r,S⟩
    obtain ⟨H,U⟩:=mem_shell.mp S
    have K:=mem_range.mp r
    exact ⟨by omega,U⟩
  · rintro ⟨H,U⟩
    have non:=GaussianInt.norm_nonneg z
    exact ⟨z.norm.toNat,mem_range.mpr (by omega),mem_shell.mpr ⟨by omega,U⟩⟩

end PowerfulEuclid.CoefficientGrowth.GaussianShells

namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

noncomputable def wholeDisk (N : ℕ) : Finset GaussianInt :=
  (((Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Icc (-(N:ℤ)) (N:ℤ))).image
    (fun v:ℤ×ℤ => (⟨v.1,v.2⟩:GaussianInt))).filter (fun z => z.norm ≤ N)

theorem mem_wholeDisk {N : ℕ} {z : GaussianInt} : z ∈ wholeDisk N ↔ z.norm ≤ N := by
  rw [wholeDisk, mem_filter]
  refine and_iff_right_of_imp ?_
  intro E
  rw [norm_squares] at E
  have box (a b : ℤ) (H : a^2+b^2 ≤ N) : a ∈ Icc (-(N:ℤ)) (N:ℤ) := by
    apply mem_Icc.mpr
    constructor <;> nlinarith only [Int.le_self_sq a, Int.le_self_sq (-a), sq_nonneg b,H]
  exact mem_image.mpr ⟨(z.re,z.im),mem_product.mpr
    ⟨box _ _ E,box _ _ (by rwa [add_comm])⟩,rfl⟩

theorem wholeDisk_normalized (N : ℕ) : (wholeDisk N).filter normalized = disk N := by
  ext z
  simp only [mem_filter, mem_wholeDisk, mem_disk]

def reflectRe (z:GaussianInt) : GaussianInt := ⟨-z.re,z.im⟩
@[simp] theorem reflectRe_twice (z:GaussianInt) : reflectRe (reflectRe z) = z := by
  cases z; simp [reflectRe]
@[simp] theorem norm_reflectRe (z:GaussianInt) : (reflectRe z).norm = z.norm := by
  simp [norm_squares,reflectRe]

abbrev Residues (L:ℕ) := ZMod L × ZMod L
def residue (L:ℕ) (z:GaussianInt) : Residues L := (z.re,z.im)
def mirror {L:ℕ} (r:Residues L) : Residues L := (-r.1,r.2)
@[simp] theorem residue_reflect (L:ℕ) (z:GaussianInt) :
    residue L (reflectRe z) = mirror (residue L z) := by simp [residue,reflectRe,mirror]
@[simp] theorem mirror_twice {L} (r:Residues L) : mirror (mirror r) = r := by simp [mirror]

noncomputable def fiber {L:ℕ} (r:Residues L) (N:ℕ) : Finset GaussianInt :=
  (wholeDisk N).filter (fun z => residue L z = r)

theorem mem_fiber {L N:ℕ} {r:Residues L} {z:GaussianInt} :
    z ∈ fiber r N ↔ z.norm ≤ N ∧ residue L z = r := by
  simp only [fiber,mem_filter,mem_wholeDisk]

theorem fiber_reflect {L N:ℕ} (r:Residues L) :
    (fiber r N).image reflectRe = fiber (mirror r) N := by
  ext z
  constructor
  · rintro H
    obtain ⟨u,U,rfl⟩ := mem_image.mp H
    obtain ⟨A,B⟩ := mem_fiber.mp U
    exact mem_fiber.mpr ⟨by simpa,by simp [B]⟩
  · intro H
    obtain ⟨A,B⟩ := mem_fiber.mp H
    exact mem_image.mpr ⟨reflectRe z,mem_fiber.mpr ⟨by simpa,by simp [B]⟩,reflectRe_twice z⟩

noncomputable def halfMass {L:ℕ} (r:Residues L) (N:ℕ) : ℤ :=
  ∑ z ∈ fiber r N, max z.re 0

theorem reflected_sum {L N:ℕ} (r:Residues L) :
    ∑ z ∈ fiber r N, z.re = halfMass r N - halfMass (mirror r) N := by
  classical
  unfold halfMass
  rw [← fiber_reflect, sum_image (fun a _ b _ E =>
    (reflectRe_twice a).symm.trans ((congrArg reflectRe E).trans (reflectRe_twice b))), ←sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  change z.re = max z.re 0 - max (-z.re) 0
  omega

end PowerfulEuclid.CoefficientGrowth.GaussianShells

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

end PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.CoefficientGrowth.GaussianShells
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro b inst N
  exact weighted_fibers (b:=b) N
