import GaussianPrimePowerTrace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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

theorem normalized_star (z:GaussianInt):normalized (star z) ↔ normalized z:=by
  change (z.re%4=1 ∧ (-z.im)%2=0) ↔ _
  unfold normalized
  omega

theorem normalized_mul_iff {u:GaussianInt} (U:normalized u) (v:GaussianInt):
    normalized (u*v) ↔ normalized v:=by
  obtain ⟨re_,im_⟩:=U
  let a:=u.re/4;let b:=u.im/2
  have A:u.re=4*a+1:=by dsimp [a];omega
  have B:u.im=2*b:=by dsimp [b];omega
  have E:(u*v).im=2*(b*v.re+2*a*v.im)+v.im:=by
    change u.re*v.im+u.im*v.re=_
    rw [A,B];ring
  have even: (u*v).im%2=0 ↔ v.im%2=0:=by rw [E];omega
  unfold normalized
  rw [even]
  have real (H:v.im%2=0):(u*v).re%4=v.re%4:=by
    let c:=v.im/2
    have C:v.im=2*c:=by dsimp [c];omega
    have F:(u*v).re=4*(a*v.re-b*c)+v.re:=by
      change u.re*v.re+(-1)*u.im*v.im=_
      rw [A,B,C];ring
    rw [F];omega
  exact ⟨fun ⟨h,e⟩=>⟨real e ▸ h,e⟩,fun ⟨h,e⟩=>⟨(real e).symm ▸ h,e⟩⟩

theorem shell_unit : shell 1={1}:=by
  ext z
  rw [mem_shell,mem_singleton]
  constructor
  · rintro ⟨H,re_,im_⟩
    rw [norm_squares] at H
    have X:=Int.natAbs_le_self_sq z.re
    have Y:=Int.natAbs_le_self_sq z.im
    have A:-1≤z.re ∧ z.re≤1:=by have :=sq_nonneg z.im;omega
    have B:-1≤z.im ∧ z.im≤1:=by have :=sq_nonneg z.re;omega
    apply Zsqrtd.ext <;> dsimp <;> omega
  · rintro rfl;decide

theorem shell_even {n:ℕ} (h:Even n):shell n=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hit
  obtain ⟨E,R,I⟩:=mem_shell.mp hit
  have r:z.re%2=1:=by omega
  rw [norm_squares] at E
  have T:=congrArg (fun a:ℤ=>a%2) E
  change (z.re^2+z.im^2)%2=(n:ℤ)%2 at T
  rw [Int.add_emod,pow_two,pow_two,Int.mul_emod z.re z.re,Int.mul_emod z.im z.im,r,I] at T
  obtain ⟨k,K⟩:=h
  omega

noncomputable def coefficient (n:ℕ):GaussianInt:=∑z∈shell n,z
#print axioms mem_shell
#print axioms normalized_mul_iff
#print axioms shell_even
end PowerfulEuclid.CoefficientGrowth.GaussianShells
