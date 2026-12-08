import DirectionalSplitEscape
import EuclideanBirthStep
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 MinkowskiSeparation.Stern

theorem left_quotient {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (xp:0≤x) (yp:0<y) (fit:x≤y) (h:ℕ):2^h*f (x/(y+h*x))=f (x/y):=by
  induction h with
  | zero=>simp
  | succ h ih=>
    let q:=y+h*x
    have qpos:0<q:=by dsimp [q];positivity
    have xq:x≤q:=by dsimp [q];nlinarith only [fit,mul_nonneg (show 0≤(h:ℝ) by positivity) xp]
    have m:x/q∈Icc (0:ℝ) 1:=⟨div_nonneg xp qpos.le,(div_le_one qpos).mpr xq⟩
    have e:=(hf.2.2.2.2 (x/q) m)
    have form:(x/q)/(1+x/q)=x/(q+x):=by field_simp [qpos.ne',(show 0<q+x by linarith).ne']
    rw [form] at e
    have den:y+((h+1:ℕ):ℝ)*x=q+x:=by dsimp [q];push_cast;ring
    rw [den,e,pow_succ]
    change 2^h*f (x/q)=_ at ih
    linarith only [ih]

theorem quotient_displacement {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (s d:ℕ) (dp:0<d):
    (2:ℝ)^(s/d)*f ((d:ℝ)/(s+d))=1-f ((s%d:ℕ)/ (d:ℝ))/2:=by
  let r:ℝ:=(s%d:ℕ)
  let D:ℝ:=d
  have Dp:0<D:=by dsimp [D];exact_mod_cast dp
  have rp:0≤r:=by dsimp [r];positivity
  have rd:r≤D:=by dsimp [r,D];exact_mod_cast (Nat.mod_lt s dp).le
  have m:r/D∈Icc (0:ℝ) 1:=⟨div_nonneg rp Dp.le,(div_le_one Dp).mpr rd⟩
  have u:r/(D+r)∈Icc (0:ℝ) 1:=⟨div_nonneg rp (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩
  have low:=hf.2.2.2.2 (r/D) m
  have symm:=hf.2.2.2.1 (r/(D+r)) u
  have form:(r/D)/(1+r/D)=r/(D+r):=by field_simp [Dp.ne',(show 0<D+r by positivity).ne']
  have inv:1-r/(D+r)=D/(D+r):=by field_simp [(show 0<D+r by positivity).ne'];ring
  rw [form] at low
  rw [inv,low] at symm
  have denom:(s:ℝ)+d=D+r+((s/d:ℕ):ℝ)*D:=by
    have t:(s%d:ℕ)+d*(s/d)=s:=Nat.mod_add_div _ _
    have z:((s%d:ℕ):ℝ)+D*((s/d:ℕ):ℝ)=(s:ℝ):=by dsimp [D];exact_mod_cast t
    dsimp [r,D] at *
    linarith only [z,mul_comm (d:ℝ) ((s/d:ℕ):ℝ)]
  rw [denom,left_quotient hf Dp.le (by positivity) (by linarith only [rp] : D≤D+r) (s/d)]
  exact symm

theorem quotient_step {n i s d:ℕ} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (fit:i<2^n)
    (sp:0<s) (dp:0<d) (form:(leftWeight n i=(s:ℤ) ∧ rightWeight n i=(s:ℤ)+d) ∨
      (rightWeight n i=(s:ℤ) ∧ leftWeight n i=(s:ℤ)+d)):
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    (2:ℝ)^(s/d)*((2:ℝ)^(n+1)*|f z-z|)=1-f ((s%d:ℕ)/(d:ℝ))/2:=by
  have S:0<(s:ℤ):=by exact_mod_cast sp
  have D:0<(d:ℤ):=by exact_mod_cast dp
  obtain ⟨U,V⟩ : 0<leftWeight n i ∧ 0<rightWeight n i:=by rcases form with ⟨h,g⟩|⟨h,g⟩ <;> omega
  have e:=exact_balanced_step hf fit U V
  dsimp only at e ⊢
  rw [e]
  have p:0≤(d:ℝ):=by positivity
  rcases form with ⟨l,r⟩|⟨r,l⟩
  · rw [l,r];push_cast
    rw [abs_of_nonpos (by linarith only [p]),max_eq_right (by linarith only [p]),show -((s:ℝ)-(s+d))=d by ring]
    exact quotient_displacement hf s d dp
  · rw [l,r];push_cast
    rw [abs_of_nonneg (by linarith only [p]),max_eq_left (by linarith only [p]),show (s:ℝ)+d-s=d by ring]
    exact quotient_displacement hf s d dp

#print axioms quotient_displacement
#print axioms quotient_step
end MinkowskiSeparation.MixedGrowth.LocalSplit
