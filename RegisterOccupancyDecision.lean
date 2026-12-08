import RegisterDescendantBracket
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Filter
open scoped Topology

private theorem grid_bound {k j t a : ℕ}
    (loc : (a:ℝ)/2^(k+t)∈Ioo ((j:ℝ)/2^k) (((j:ℝ)+1)/2^k)) :
    2^t*j<a ∧ a<2^t*(j+1) := by
  have scale (i:ℕ):((2^t*i:ℕ):ℝ)/2^(k+t)=(i:ℝ)/2^k:=by
    push_cast;rw [pow_add];field_simp
  have s:=scale (j+1)
  simp only [Nat.cast_add,Nat.cast_one] at s
  rw [←scale j,←s] at loc
  have pos:0<(2:ℝ)^(k+t):=by positivity
  exact ⟨by exact_mod_cast (div_lt_div_iff_of_pos_right pos).mp loc.1,by exact_mod_cast (div_lt_div_iff_of_pos_right pos).mp loc.2⟩

private theorem between_signs {P:ℕ→Prop} {lo hi i j:ℕ} (li:lo≤ i) (lj:lo≤ j)
    (ir:i<hi) (jr:j<hi) (p:P i) (q:¬P j) : ∃ v:ℕ,lo≤v ∧ v<hi ∧ ¬(P v ↔ P (v+1)) := by
  rcases lt_trichotomy i j with a|a|a
  · obtain ⟨v,low,high,l,r⟩:=adjacent_change a p q
    exact ⟨v,by omega,by omega,fun h=>r (h.mp l)⟩
  · exact False.elim (q (a ▸ p))
  · obtain ⟨v,low,high,l,r⟩:=adjacent_change (P:=fun k=>¬P k) a q (not_not_intro p)
    exact ⟨v,by omega,by omega,fun h=>r (fun u=>l (h.mpr u))⟩

theorem find_at_crossing {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {k j : ℕ} (sub : cell k j⊆cell 16 27549) (fit : j<2^k)
    {x : ℝ} (hx : x∈cell k j) (fx : f x=x) (noc : ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)) : ∃ t:ℕ,findBracket t (encode (mesh k j))=true := by
  let L:ℝ:=(j:ℝ)/2^k
  let R:ℝ:=((j:ℝ)+1)/2^k
  have half:=unit (sub hx)
  have nd:=fun i=>Orbit.no_left_dyadic hf half fx k i
  have inner : x∈Ioo L R:=⟨hx.1.lt_of_ne (fun eq=>nd j eq.symm),
    hx.2.lt_of_ne (fun eq=>nd (j+1) (by simpa only [Nat.cast_add,Nat.cast_one] using eq))⟩
  have nh:=Ioo_mem_nhds inner.1 inner.2
  have pos : ∃ t∈Ioo L R,t<f t:=by
    by_contra! neg
    apply noc;left
    filter_upwards [nh] with y hy
    change f y-y≤f x-x;rw [fx];linarith only [neg y hy]
  have neg : ∃ t∈Ioo L R,f t<t:=by
    by_contra! pos
    apply noc;right
    filter_upwards [nh] with y hy
    change f x-x≤f y-y;rw [fx];linarith only [pos y hy]
  obtain ⟨u,uw,up⟩:=pos
  obtain ⟨v,vw,vp⟩:=neg
  have dom {t:ℝ} (h:t∈Ioo L R):t∈Ioo (0:ℝ) 1:=by
    have e:=unit (sub (Ioo_subset_Icc_self h));exact ⟨e.1,by linarith only [e.2]⟩
  have ct {t:ℝ} (h:t∈Ioo L R):ContinuousAt f t:=hf.1.continuousAt (Icc_mem_nhds (dom h).1 (dom h).2)
  let y (t:ℝ) (n:ℕ):ℝ:=(address t n:ℝ)/2^n
  have U:∀ᶠ n:ℕ in atTop,y u n∈Ioo L R ∧ y u n<f (y u n):=
    (dyadic_approach (dom uw).1.le) (inter_mem (Ioo_mem_nhds uw.1 uw.2) (continuousAt_id.eventually_lt (ct uw) up))
  have V:∀ᶠ n:ℕ in atTop,y v n∈Ioo L R ∧ f (y v n)<y v n:=
    (dyadic_approach (dom vw).1.le) (inter_mem (Ioo_mem_nhds vw.1 vw.2) ((ct vw).eventually_lt continuousAt_id vp))
  obtain ⟨n,⟨⟨u0,u1⟩,⟨v0,v1⟩⟩,nk⟩:=(U.and V |>.and (eventually_ge_atTop k)).exists
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le nk
  have ub:=grid_bound u0
  have vb:=grid_bound v0
  have cap:2^t*(j+1)≤2^(k+t):=by rw [pow_add,mul_comm (2^k)];exact Nat.mul_le_mul_left _ fit
  have hp:0<residual (k+t) (address u (k+t)):=by
    by_contra! h
    exact (not_lt_of_ge ((endpoint_sides hf _ _ (ub.2.le.trans cap)).1 h)) u1
  have hn:¬0<residual (k+t) (address v (k+t)):=by
    intro h
    exact (not_lt_of_ge ((endpoint_sides hf _ _ (vb.2.le.trans cap)).2 h.le)) v1
  obtain ⟨i,lo,hi,flip⟩:=between_signs (P:=fun i=>0<residual (k+t) i) ub.1.le vb.1.le ub.2 vb.2 hp hn
  exact ⟨t,found_at_descendant hf t k j i sub fit lo hi (sign_change_is_bracket _ _ flip)⟩

theorem find_complete {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest)
    {k j : ℕ} (sub : cell k j⊆cell 16 27549) (fit : j<2^k)
    {x : ℝ} (hx : x∈cell k j) (fx : f x=x) : ∃ t:ℕ,findBracket t (encode (mesh k j))=true :=
  find_at_crossing hf sub fit hx fx (no_tangent_of_test test hf (unit (sub hx)) fx)

theorem sibling_halts {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (crosses:∀ x∈Ioo (0:ℝ) (1/2), f x=x → ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x)) (n:ℕ) :
    ∃ t:ℕ,(findBracket t (other (registers n)) || extinct t (other (registers n)))=true := by
  rw [←encode_sibling,(sibling_shape n).1]
  by_cases found:∃ x∈discarded n,f x=x
  · obtain ⟨x,h,fx⟩:=found
    obtain ⟨t,cert⟩:=find_at_crossing hf (discarded_seed n) (sibling_shape n).2 h fx (crosses x (unit (discarded_seed n h)) fx)
    exact ⟨t,by simp [cert]⟩
  · obtain ⟨t,cert⟩:=(no_sound_iff hf (discarded_seed n) (sibling_shape n).2).mpr (fun x h fx=>found ⟨x,h,fx⟩)
    exact ⟨t,by simp [cert]⟩

theorem register_halts (test : finiteRepeatTest) {k j : ℕ} (sub : cell k j⊆cell 16 27549) (fit : j<2^k) :
    ∃ t:ℕ, (findBracket t (encode (mesh k j)) || extinct t (encode (mesh k j)))=true := by
  let hf:=MinkowskiConstruction.exists_question
  by_cases has:∃ x∈cell k j,MinkowskiConstruction.minkowski x=x
  · obtain ⟨x,h,eq⟩:=has
    obtain ⟨t,done⟩:=find_complete hf test sub fit h eq
    exact ⟨t,by simp [done]⟩
  · obtain ⟨t,done⟩:=(no_sound_iff hf sub fit).mpr (fun x h eq=>has ⟨x,h,eq⟩)
    exact ⟨t,by simp [done]⟩

def registerOccupied (test : finiteRepeatTest) (k j : ℕ) (sub : cell k j⊆cell 16 27549) (fit : j<2^k) : Bool :=
  findBracket (Nat.find (register_halts test sub fit)) (encode (mesh k j))

theorem register_decides {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest) (k j : ℕ)
    (sub : cell k j⊆cell 16 27549) (fit : j<2^k) :
    registerOccupied test k j sub fit=true ↔ ∃ x∈cell k j,f x=x := by
  let t:=Nat.find (register_halts test sub fit)
  have done:(findBracket t (encode (mesh k j)) || extinct t (encode (mesh k j)))=true:=Nat.find_spec (register_halts test sub fit)
  constructor
  · exact find_sound hf t k j fit
  · rintro ⟨x,h,eq⟩
    change findBracket t (encode (mesh k j))=true
    simp only [Bool.or_eq_true] at done
    exact done.resolve_right (fun dead=>(no_sound_iff hf sub fit).mp ⟨_,dead⟩ x h eq)

#print axioms find_complete
#print axioms register_decides
end MinkowskiSeparation.Bisection.Occupancy

