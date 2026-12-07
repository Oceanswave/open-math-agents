import FlatTailChart
import BoundedTreeCertificate
open private MinkowskiSeparation.CenterGrowth.natural_live from BoundedPathEvidence
open private MinkowskiSeparation.Strong.Deep.cross' MinkowskiSeparation.Strong.Deep.positiveDen from FlatTailChart
namespace MinkowskiSeparation.Strong.Deep
open MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set
def window (z:ℝ) := 27549 ≤ 65536*z ∧ 65536*z ≤ 27550
private theorem orientation : terminal.b*terminal.c=terminal.a*terminal.d+1:=by decide +kernel
private theorem original_secant {x y:ℝ} (hx:x∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) :
    original y-original x=(y-x)/(blend terminal.b terminal.d x*blend terminal.b terminal.d y):=by
  have orient : (terminal.b:ℝ)*terminal.c=(terminal.d:ℝ)*terminal.a+1:=by
    rw [mul_comm (terminal.d:ℝ)];exact_mod_cast orientation
  have cross:=MinkowskiSeparation.Strong.Deep.cross' (x:=x) (y:=y) orient
  change blend terminal.a terminal.c y/blend terminal.b terminal.d y-blend terminal.a terminal.c x/blend terminal.b terminal.d x=_
  field_simp [(MinkowskiSeparation.Strong.Deep.positiveDen hx).ne',(MinkowskiSeparation.Strong.Deep.positiveDen hy).ne']
  linarith only [cross]

theorem original_strict : StrictMonoOn original (Icc (0:ℝ) 1):=by
  intro x hx y hy lt
  apply sub_pos.mp
  rw [original_secant hx hy]
  exact div_pos (sub_pos.mpr lt) (mul_pos (MinkowskiSeparation.Strong.Deep.positiveDen hx) (MinkowskiSeparation.Strong.Deep.positiveDen hy))

private theorem between {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (win:window z) (fix:f z=z) :
    (terminal.a:ℝ)/terminal.b ≤ z ∧ z ≤ (terminal.c:ℝ)/terminal.d:=by
  obtain ⟨l,r⟩:=win
  have mem : z∈Icc (0:ℝ) 1:=⟨by linarith only [l],by linarith only [r]⟩
  obtain ⟨i,hi,low,up,il,iu⟩:=locate hf mem 2000005
  rw [fix] at il iu
  obtain ⟨a,b,c,d⟩:=MinkowskiSeparation.CenterGrowth.natural_live l r low up ⟨il,iu⟩
  have live:Live (mesh 2000005 i):=⟨⟨a,b⟩,c,d⟩
  have idx:=unique_at_two_million i hi live
  have eq:= (locked_depth locked2000005 Jump.cell_dyadic_scale).1
  change ((mesh 2000005 i).a:ℝ)/(mesh 2000005 i).b ≤ z at low
  change z ≤ ((mesh 2000005 i).c:ℝ)/(mesh 2000005 i).d at up
  rw [idx,←eq] at low up
  exact ⟨low,up⟩

private theorem endpoints : window (original 0) ∧ window (original 1):=by
  have cert:27549*terminal.b≤65536*terminal.a ∧ 65536*terminal.a≤27550*terminal.b ∧
    27549*terminal.d≤65536*terminal.c ∧ 65536*terminal.c≤27550*terminal.d ∧ 0<terminal.b ∧ 0<terminal.d:=by decide +kernel
  obtain ⟨le0,ge0,le1,ge1,bp,dp⟩:=cert
  have b : 0<(terminal.b:ℝ):=by exact_mod_cast bp
  have d : 0<(terminal.d:ℝ):=by exact_mod_cast dp
  simp only [window,original,Chart.frac,sub_zero,sub_self,mul_one,mul_zero,add_zero,zero_add,mul_div_assoc']
  constructor
  · constructor
    · apply (le_div_iff₀ b).mpr;exact_mod_cast le0
    · apply (div_le_iff₀ b).mpr;exact_mod_cast ge0
  · constructor
    · apply (le_div_iff₀ d).mpr;exact_mod_cast le1
    · apply (div_le_iff₀ d).mpr;exact_mod_cast ge1

theorem fixed_bijection {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    BijOn original {t | t∈Icc (0:ℝ) 1 ∧ f t=slopeTarget t} {z | window z ∧ f z=z}:=by
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  refine ⟨?_,fun x hx y hy eq=>original_strict.injOn hx.1 hy.1 eq,?_⟩
  · rintro t ⟨ht,hit⟩
    have a:=original_strict.monotoneOn h0 ht ht.1
    have b:=original_strict.monotoneOn ht h1 ht.2
    exact ⟨⟨by linarith only [endpoints.1.1,a],by linarith only [endpoints.2.2,b]⟩,(fixed_iff hf ht).mpr hit⟩
  · rintro z ⟨win,fix⟩
    have lr:=between hf win fix
    have endpoints' : original 0=(terminal.a:ℝ)/terminal.b ∧ original 1=(terminal.c:ℝ)/terminal.d:=by
      simp [original,Chart.frac]
    have cover : z∈Icc (original 0) (original 1):=by rwa [endpoints'.1,endpoints'.2]
    have cont : ContinuousOn original (Icc (0:ℝ) 1):=by
      change ContinuousOn (fun t:ℝ=>blend terminal.a terminal.c t/blend terminal.b terminal.d t) _
      apply ContinuousOn.div
      · unfold blend;fun_prop
      · unfold blend;fun_prop
      · intro t ht;exact (MinkowskiSeparation.Strong.Deep.positiveDen ht).ne'
    obtain ⟨t,ht,eq⟩:=intermediate_value_Icc zero_le_one cont cover
    refine ⟨t,⟨ht,(fixed_iff hf ht).mp ?_⟩,eq⟩
    rwa [eq]
#print axioms fixed_bijection
end MinkowskiSeparation.Strong.Deep
