import CentralSplitMargins
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 Bisection Chords Chords.BirthFan

theorem coarsest_dyadic_denominator {n i k e:ℕ} {l u:ℝ}
    (lo:(i:ℝ)/2^n≤l) (hi:u≤((i:ℝ)+1)/2^n) (mem:(k:ℝ)/2^e∈Ioo l u):n+1≤e:=by
  by_contra! early
  let d:=n-e
  have sum:n=e+d:=by dsimp[d];omega
  have N:0<(2:ℝ)^n:=by positivity
  have up:i<(k*2^d:ℕ):=by
    have h:=(div_lt_div_iff₀ N (by positivity : 0<(2:ℝ)^e)).mp (lo.trans_lt mem.1)
    rw [sum,pow_add] at h
    have t:(i:ℝ)<(k:ℝ)*2^d:=by
      apply (mul_lt_mul_iff_left₀ (by positivity : 0<(2:ℝ)^e)).mp
      nlinarith only [h]
    exact_mod_cast t
  have dn:k*2^d < i+1:=by
    have h:=(div_lt_div_iff₀ (by positivity : 0<(2:ℝ)^e) N).mp (mem.2.trans_le hi)
    rw [sum,pow_add] at h
    have t:(k:ℝ)*2^d<(i:ℝ)+1:=by
      apply (mul_lt_mul_iff_left₀ (by positivity : 0<(2:ℝ)^e)).mp
      nlinarith only [h]
    exact_mod_cast t
  omega

theorem simultaneous_minima {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℝ}
    (wl:l∈Ioo (5/12:ℝ) (3/7)) (wu:u∈Ioo (5/12:ℝ) (3/7)) (fl:f l=l) (fu:f u=u)
    (sl:Separated l) (su:Separated u) (lu:l<u):
    ∃ n i:ℕ,i<2^n ∧ let v:=mesh n i;let p:=v.a+v.c;let q:=v.b+v.d
      let y:ℝ:=(p:ℝ)/q;let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
      y∈Ioo l u ∧ z∈Ioo l u ∧ f y=z ∧ splitClear n i p q (max 12 (Nat.log 2 q+1)) ∧
      (∀a b:ℕ,0<b → (a:ℝ)/b∈Ioo l u → q≤b ∧ (b=q → a=p)) ∧
      ∀k e:ℕ,(k:ℝ)/2^e∈Ioo l u → n+1≤e:=by
  have L:l∈Ioo (0:ℝ) 1:=⟨by linarith [wl.1],by linarith [wl.2]⟩
  have U:u∈Ioo (0:ℝ) 1:=⟨by linarith [wu.1],by linarith [wu.2]⟩
  obtain ⟨n,i,fit,left,right,mid⟩:=coarsest_split L.1 U.2 lu
  refine ⟨n,i,fit,?_⟩
  let q:=(mesh n i).b+(mesh n i).d
  let p:=(mesh n i).a+(mesh n i).c
  have qp:0<q:=add_pos (positive n i) (positive n (i+1))
  have val:centralValue n i=(p:ℝ)/q:=by simpa only [p,q,Nat.cast_add] using central_is_mediant n i
  obtain ⟨inside,img,all_⟩:=central_pair hf L U fl fu fit left right mid
  rw [val] at inside img
  have seed:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7):=⟨wl.1.trans inside.1,inside.2.trans wu.2⟩
  have cap:q<2^(max 12 (Nat.log 2 q+1)):=(Nat.lt_pow_succ_log_self (by decide : 1<2) q).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  exact ⟨inside,mid,img,split_margins sl su qp (le_max_left ..) cap seed left right inside,all_,
    fun _ _ hit=>coarsest_dyadic_denominator left right hit⟩

#print axioms coarsest_dyadic_denominator
#print axioms simultaneous_minima
end MinkowskiSeparation.MixedGrowth

