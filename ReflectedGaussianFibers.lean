import WeightedGaussianDisks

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

#print axioms reflected_sum
end PowerfulEuclid.CoefficientGrowth.GaussianShells
