import RationalAffineCrossing
import CensusBrackets
namespace MinkowskiSeparation.Bisection.Occupancy
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter CenterGrowth MixedGrowth.Chords
open scoped Topology

def inside (k j n i : ℕ) : Prop := j*(vertex n i).2 < 2^k*(vertex n i).1 ∧
  2^k*(vertex n i).1 < (j+1)*(vertex n i).2
instance (k j n i : ℕ) : Decidable (inside k j n i):=by unfold inside;infer_instance

def below (n i : ℕ) : Prop := i*(vertex n i).2 < 2^n*(vertex n i).1
instance (n i : ℕ) : Decidable (below n i):=by unfold below;infer_instance

def hitAt (k j n : ℕ) : Bool := decide
  ((∃ i : Fin (2^n),inside k j n i ∧ higher n i) ∧ (∃ i : Fin (2^n),inside k j n i ∧ below n i))

def emptyAt (k j n : ℕ) : Bool := decide
  (∀ i : Fin (2^n),overlaps n i k j → ¬Live (mesh n i))

theorem inside_iff (k j n i : ℕ) : inside k j n i ↔
    point n i∈Ioo ((j:ℝ)/2^k) (((j:ℝ)+1)/2^k) := by
  have dp : 0 < ((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have pp : 0 < (2:ℝ)^k:=by positivity
  change _ ↔ _ < _ ∧ _ < _
  unfold point inside
  rw [div_lt_div_iff₀ pp dp,div_lt_div_iff₀ dp pp]
  norm_cast
  rw [Nat.mul_comm (2^k) (vertex n i).1]

theorem below_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (hi : i ≤ 2^n) :
    below n i ↔ f (point n i) < point n i := by
  rw [(mesh_value hf hi).2]
  unfold below point
  rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast positive n i)]
  norm_cast
  rw [Nat.mul_comm (2^n) (vertex n i).1]

theorem empty_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {k j : ℕ}
    (sub : cell k j⊆cell 16 27549) : (∃ n,emptyAt k j n=true) ↔ ∀ x∈cell k j,f x≠x := by
  rw [←clear_iff hf sub]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,fun i fit=>of_decide_eq_true h (⟨i,fit⟩ : Fin (2^n))⟩
  · rintro ⟨n,h⟩
    exact ⟨n,decide_eq_true (fun i=>h i i.isLt)⟩

theorem hit_sound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {k j n : ℕ}
    (sub : cell k j⊆cell 16 27549) (hit : hitAt k j n=true) :
    ∃ x∈cell k j,f x=x := by
  obtain ⟨⟨l,lwin,lp⟩,⟨r,rwin,rp⟩⟩:=of_decide_eq_true hit
  have l0:point n l∈cell k j:=Ioo_subset_Icc_self ((inside_iff ..).mp lwin)
  have r0:point n r∈cell k j:=Ioo_subset_Icc_self ((inside_iff ..).mp rwin)
  have plus:= (sign_mesh hf l.isLt.le).mp lp
  have minus:= (below_iff hf r.isLt.le).mp rp
  have dom:cell k j ⊆ Icc (0:ℝ) 1:=by
    intro t h;have u:=unit (sub h);exact ⟨u.1.le,by linarith only [u.2]⟩
  have cont : ContinuousOn (fun t=>f t-t) (cell k j):=(hf.1.mono dom).sub continuousOn_id
  have c : (fun t=>f t-t) '' (cell k j) |>.OrdConnected:=
    (isPreconnected_Icc.image _ cont).ordConnected
  have at0 : (0:ℝ)∈(fun t=>f t-t) '' (cell k j):=
    c.out ⟨_,r0,rfl⟩ ⟨_,l0,rfl⟩ ⟨sub_nonpos.mpr minus.le,sub_nonneg.mpr plus.le⟩
  obtain ⟨x,hx,eq⟩:=at0
  exact ⟨x,hx,sub_eq_zero.mp eq⟩

theorem hit_complete {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest) {k j : ℕ}
    (sub : cell k j⊆cell 16 27549) {x : ℝ} (hx : x∈cell k j) (fx : f x=x) :
    ∀ᶠ n : ℕ in atTop,hitAt k j n=true := by
  let L:ℝ:=(j:ℝ)/2^k
  let R:ℝ:=((j:ℝ)+1)/2^k
  have half:=unit (sub hx)
  have nd:=fun i=>Orbit.no_left_dyadic hf half fx k i
  have inner : x∈Ioo L R:=⟨hx.1.lt_of_ne (fun eq=>nd j eq.symm),
    hx.2.lt_of_ne (fun eq=>nd (j+1) (by simpa only [Nat.cast_add,Nat.cast_one] using eq))⟩
  have nh:=Ioo_mem_nhds inner.1 inner.2
  have noc:=no_tangent_of_test test hf half fx
  have yes : ∃ t∈Ioo L R,t<f t:=by
    by_contra! neg
    apply noc;left
    filter_upwards [nh] with y hy
    change f y-y ≤ f x-x;rw [fx];linarith only [neg y hy]
  have no : ∃ t∈Ioo L R,f t<t:=by
    by_contra! pos
    apply noc;right
    filter_upwards [nh] with y hy
    change f x-x ≤ f y-y;rw [fx];linarith only [pos y hy]
  obtain ⟨u,uw,up⟩:=yes
  obtain ⟨v,vw,vp⟩:=no
  have dom {t:ℝ} (win:t∈Ioo L R):t∈Ioo (0:ℝ) 1:=by
    have t0:=unit (sub (Ioo_subset_Icc_self win));exact ⟨t0.1,by linarith only [t0.2]⟩
  have ct {t:ℝ} (h:t∈Ioo L R):ContinuousAt f t:=
    hf.1.continuousAt (Icc_mem_nhds (dom h).1 (dom h).2)
  have A:{t:ℝ| t∈Ioo L R ∧ t<f t}∈𝓝 u:=inter_mem (Ioo_mem_nhds uw.1 uw.2) (continuousAt_id.eventually_lt (ct uw) up)
  have B:{t:ℝ| t∈Ioo L R ∧ f t<t}∈𝓝 v:=inter_mem (Ioo_mem_nhds vw.1 vw.2) ((ct vw).eventually_lt continuousAt_id vp)
  obtain ⟨n1,h1⟩:=row_at hf (Ioo_subset_Icc_self (dom uw)) A
  obtain ⟨n2,h2⟩:=row_at hf (Ioo_subset_Icc_self (dom vw)) B
  apply eventually_atTop.mpr
  refine ⟨max n1 n2,fun n hn=>?_⟩
  obtain ⟨a,aa,aw,ap⟩:=h1 n (by omega)
  obtain ⟨b,bb,bw,bp⟩:=h2 n (by omega)
  exact decide_eq_true ⟨⟨⟨a,aa⟩,(inside_iff ..).mpr aw,(sign_mesh hf aa.le).mpr ap⟩,
    ⟨⟨b,bb⟩,(inside_iff ..).mpr bw,(below_iff hf bb.le).mpr bp⟩⟩

#print axioms hit_sound
#print axioms hit_complete
#print axioms empty_iff
end MinkowskiSeparation.Bisection.Occupancy

