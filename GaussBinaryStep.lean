import HalfLocal
import DyadicOrbit
open private OMA.P_oeis_a048820_R1_H2.iter_left OMA.P_oeis_a048820_R1_H2.minkRange from HalfLocal

namespace MinkowskiCF
open Set OMA.S_oeis_a048820

noncomputable def coefficient (x : ℝ) : ℕ := ⌊1/x⌋₊
noncomputable def G (x : ℝ) := 1/x-coefficient x

def Inside (n j : ℕ) (y : ℝ) := (j:ℝ)<(2:ℝ)^n*y ∧ (2:ℝ)^n*y<j+1

theorem gauss_equation {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) :
    G x∈Ico (0:ℝ) 1 ∧ (2:ℝ)^(coefficient x)*f x=2-f (G x) := by
  have inv : 1<1/x:=(one_lt_div hx.1).mpr hx.2
  have a : 1≤coefficient x:=Nat.le_floor (by simpa using inv.le)
  have ga : G x∈Ico (0:ℝ) 1:=⟨sub_nonneg.mpr (Nat.floor_le (by linarith)),by
    unfold G coefficient
    linarith [Nat.lt_floor_add_one (1/x)]⟩
  refine ⟨ga,?_⟩
  have e : 1+(G x)+(coefficient x-1:ℕ)=1/x:=by
    rw [Nat.cast_sub a,Nat.cast_one];unfold G;ring
  have h:=OMA.P_oeis_a048820_R1_H2.iter_left hf (1+G x) (by linarith [ga.1]) (coefficient x-1)
  rw [e,one_div_one_div] at h
  have pos : 0<1+G x:=by linarith [ga.1]
  have unit : G x/(1+G x)∈Icc (0:ℝ) 1:=⟨div_nonneg ga.1 pos.le,(div_le_one pos).mpr (by linarith)⟩
  have v:=hf.2.2.2.1 _ unit
  rw [show 1-G x/(1+G x)=1/(1+G x) by field_simp;ring] at v
  rw [hf.2.2.2.2 _ ⟨ga.1,ga.2.le⟩] at v
  have pow : (2:ℝ)^(coefficient x)=(2:ℝ)^(coefficient x-1)*2:=by
    rw [←pow_succ,show coefficient x-1+1=coefficient x by omega]
  rw [pow]
  have mul:=(eq_div_iff (by positivity)).mp h
  linarith only [mul,v]

theorem read_step {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) {n j : ℕ} (word : Inside n j (f x)) (nonzero : 0<j) (fit : j.log2<n) :
    let m:=j.log2
    let k:=n-m
    let t:=2^(m+1)-1-j
    coefficient x=k ∧ G x∈Ioo (0:ℝ) 1 ∧ Inside m t (f (G x)) ∧
      (2:ℝ)^m*f (G x)-t=1-((2:ℝ)^n*f x-j) := by
  let m:=j.log2
  let k:=n-m
  let t:=2^(m+1)-1-j
  change coefficient x=k ∧ G x∈Ioo (0:ℝ) 1 ∧ Inside m t (f (G x)) ∧ _
  have sum : m+k=n:=by dsimp [m,k];omega
  have eq := gauss_equation hf hx
  have range:=OMA.P_oeis_a048820_R1_H2.minkRange hf (G x) ⟨eq.1.1,eq.1.2.le⟩
  have lo : 2^m≤j:=Nat.log2_self_le nonzero.ne'
  have hi : j<2^(m+1):=Nat.lt_log2_self
  have small : (2:ℝ)^m≤j:=by exact_mod_cast lo
  have large : (j:ℝ)+1≤(2:ℝ)^m*2:=by exact_mod_cast (by rw [←pow_succ];omega : j+1≤2^m*2)
  have posm : (0:ℝ)<2^m:=by positivity
  have scale : (2:ℝ)^n*f x=2^m*(2^k*f x):=by rw [←mul_assoc,←pow_add,sum]
  have bounds : 1<(2:ℝ)^k*f x ∧ (2:ℝ)^k*f x<2:=by
    constructor
    · apply (mul_lt_mul_iff_right₀ posm).mp
      rw [mul_one,←scale]
      exact small.trans_lt word.1
    · apply (mul_lt_mul_iff_right₀ posm).mp
      rw [←scale]
      exact word.2.trans_le large
  have yp : 0<f x:=by
    by_contra! h
    have h':=mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ)≤2^k) h
    linarith [bounds.1]
  have exactA : coefficient x=k:=by
    rcases lt_trichotomy (coefficient x) k with lt|same|lt
    · have h:=(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : coefficient x+1≤k))
      have u:=mul_le_mul_of_nonneg_right h yp.le
      rw [pow_succ] at u
      nlinarith only [u,bounds.2,eq.2,range.2]
    · exact same
    · have h:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : k+1≤coefficient x)
      have u:=mul_le_mul_of_nonneg_right h yp.le
      rw [pow_succ] at u
      nlinarith only [u,bounds.1,eq.2,range.1]
  have gv:=eq.2
  rw [exactA] at gv
  have gx : 0<G x:=by
    by_contra! bad
    rw [le_antisymm bad eq.1.1,hf.2.1] at gv
    linarith [bounds.2]
  have nat : t+j+1=2^(m+1):=by dsimp [t];omega
  have real : (t:ℝ)+j+1=(2:ℝ)^m*2:=by rw [←pow_succ];exact_mod_cast nat
  have identity : (2:ℝ)^m*f (G x)-t=1-((2:ℝ)^n*f x-j) := by
    rw [scale,gv];nlinarith only [real]
  exact ⟨exactA,⟨gx,eq.1.2⟩,⟨by linarith only [identity,word.2],by linarith only [identity,word.1]⟩,identity⟩
#print axioms read_step
end MinkowskiCF

