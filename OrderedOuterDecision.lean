import ExtremalAreaFloor
import FiveByIntegerPrefixes
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def outerCell (left:Bool) (n i:ℕ):Prop:=normalCell n i ∧ (16≤n →
    2^n≤2*(n+1)^2*meshArea n i ∧
    if left then (i-1)*den n (i-1)≤2^n*(vertex n (i-1)).1
    else 2^n*(vertex n (i+2)).1≤(i+2)*den n (i+2))
instance (l:Bool) (n i:ℕ):Decidable (outerCell l n i):=by unfold outerCell;infer_instance

def OrderedOuterDecision:Prop:=∀ h:ℕ,∃ n:ℕ,h≤n ∧ ∀ i j:ℕ,i≤j →
    outerCell true n i → outerCell false n j → i/2^(n-h)=j/2^(n-h)

theorem outer_cell_of_side {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:Bool)
    (out:if side then LeftOuter f x else RightOuter f x) (n:ℕ):outerCell side n (address x n):=by
  let i:=address x n
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have either:LeftOuter f x ∨ RightOuter f x:=by cases side <;> simp_all
  have exp_:ExponentAtMostTwo x:=by
    rcases either with l|u
    · exact exponent_left hf half fx win.1 (fun _ a b=>(l _ ⟨a,b⟩).le)
    · exact exponent_right hf half fx win.2 (fun _ a b=>(u _ ⟨a,b⟩).le)
  refine ⟨normal_cell_of_exponent hf win fx exp_ n,fun large=>⟨?_,?_⟩⟩
  · rw [←address_area_eq half.1.le (by linarith [half.2])]
    exact outer_area_floor hf win fx either large
  obtain ⟨ip,sz,low,high⟩:=outer_indices hf half fx large
  change 0 < i at ip;change i+2≤2^n at sz
  obtain ⟨L,U⟩:=cell_address half.1.le n
  change (i:ℝ)≤(2:ℝ)^n*x at L
  change (2:ℝ)^n*x<(i:ℝ)+1 at U
  have P:0<(2:ℝ)^n:=by positivity
  cases side with
  | false=>
    simp only [Bool.false_eq_true,if_false] at out ⊢
    apply rightSignAt hf half fx out sz
    · apply (lt_div_iff₀ P).mpr;push_cast;linarith only [U,mul_comm x ((2:ℝ)^n)]
    · simpa only [Nat.cast_add,Nat.cast_ofNat] using high
  | true=>
    simp only [if_true] at out ⊢
    apply leftSignAt hf half fx out (show i-1≤2^n by omega)
    · apply (div_lt_iff₀ P).mpr;rw [Nat.cast_sub ip,Nat.cast_one];linarith only [L,mul_comm x ((2:ℝ)^n)]
    · simpa only [Nat.cast_sub ip,Nat.cast_one] using low

theorem ordered_outer_iff:OrderedOuterDecision ↔ UniformCellDecision:=by
  let hf:=MinkowskiConstruction.exists_question
  constructor
  · intro check
    obtain ⟨l,u,wl,wu,fl,fu,left,right,bound⟩:=extremal_outer hf
    have lp:0≤l:=by linarith [wl.1]
    have up:0≤u:=by linarith [wu.1]
    have lu:l≤u:=(bound l ⟨wl.1.le,wl.2.le⟩ fl).2
    have eq:l=u:=by
      apply equal_of_same_addresses lp up
      intro h
      obtain ⟨n,hn,all⟩:=check h
      have ord:address l n≤address u n:=Nat.floor_mono (mul_le_mul_of_nonneg_left lu (by positivity))
      simpa only [address_div lp hn,address_div up hn] using
        all _ _ ord (outer_cell_of_side hf wl fl true left n) (outer_cell_of_side hf wu fu false right n)
    apply (decision_iff_unique hf).mpr
    intro a wa b wb fa fb _ _
    obtain ⟨al,au⟩:=bound a ⟨wa.1.le,wa.2.le⟩ fa
    obtain ⟨bl,bu⟩:=bound b ⟨wb.1.le,wb.2.le⟩ fb
    linarith only [eq,al,au,bl,bu]
  · intro check h
    obtain ⟨n,hn,all⟩:=check h
    exact ⟨n,hn,fun i j _ a b=>all i j a.1 b.1⟩

theorem five_iff_ordered_outer:(type_of% @OMA.S_oeis_a048820.main) ↔ OrderedOuterDecision:=
    five_iff_integer_prefixes.trans ordered_outer_iff.symm
#print axioms outer_cell_of_side
#print axioms five_iff_ordered_outer
end MinkowskiSeparation.MixedGrowth

