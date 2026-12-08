import ExtremalRationalCells
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Chords.BirthFan

def extremalCandidate (v:Bool) (n i:ℕ):Prop:=
  normalCell n i ∧
    (∀u:Fin (n+1),16≤u.val → let j:=i/2^(n-u.val)
      let a:=den u.val j;let b:=den u.val (j+1)
      2^u.val≤2*(if v then b else a)*(a+b)) ∧
    ∀q:Fin (n+1),∀p:Fin q.val,0<p.val → p.val.Coprime q.val →
      5*q.val<12*p.val → 7*p.val<3*q.val → clearsRational n i p.val q.val

instance (v:Bool) (n i:ℕ):Decidable (extremalCandidate v n i):=by
  unfold extremalCandidate clearsRational
  infer_instance

theorem candidate_on_side {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) (n:ℕ):extremalCandidate v n (address x n):=by
  have either:LeftOuter f x ∨ RightOuter f x:=by cases v <;> simp_all
  have xp:0≤x:=by linarith [win.1]
  have xu:x<1:=by linarith [win.2]
  have prev:=outer_cell_of_side hf win fx (!v) (by cases v <;> assumption) n
  refine ⟨prev.1,?_,?_⟩
  · intro u late
    have le_:u.val≤n:=by have z:=u.isLt;omega
    dsimp only
    rw [address_div xp le_]
    have z:=sided_prefix hf win fx v out late
    dsimp only at z
    rw [pair_address xp xu] at z
    exact z
  · intro q p pp co lo hi
    exact separated_cell xp (separated_on_side hf win fx either) pp p.isLt co ⟨lo,hi⟩ n

def extremalPrefixAgreement:Prop:=∀h:ℕ,∃n:ℕ,h≤n ∧ ∀i j:ℕ,i≤j → extremalCandidate false n i →
    extremalCandidate true n j → i/2^(n-h)=j/2^(n-h)

theorem extremal_prefix_iff_five:(type_of% @OMA.S_oeis_a048820.main) ↔ extremalPrefixAgreement:=by
  rw [five_iff_integer_prefixes]
  constructor
  · intro agreed h
    obtain ⟨n,hn,same⟩:=agreed h
    exact ⟨n,hn,fun i j _ li rj=>same i j li.1 rj.1⟩
  · intro check
    let hf:=MinkowskiConstruction.exists_question
    obtain ⟨l,u,wl,wu,fl,fu,left,right,bound⟩:=extremal_outer hf
    have lp:0≤l:=by linarith [wl.1]
    have up:0≤u:=by linarith [wu.1]
    have lu:l≤u:=(bound l ⟨wl.1.le,wl.2.le⟩ fl).2
    have eq:l=u:=by
      apply equal_of_same_addresses lp up
      intro h
      obtain ⟨n,hn,agree⟩:=check h
      have ord:address l n≤address u n:=Nat.floor_mono (mul_le_mul_of_nonneg_left lu (by positivity))
      have L:=candidate_on_side hf wl fl false left n
      have R:=candidate_on_side hf wu fu true right n
      simpa only [address_div lp hn,address_div up hn] using agree _ _ ord L R
    apply (decision_iff_unique hf).mpr
    intro a wa b wb fa fb _ _
    obtain ⟨al,au⟩:=bound a ⟨wa.1.le,wa.2.le⟩ fa
    obtain ⟨bl,bu⟩:=bound b ⟨wb.1.le,wb.2.le⟩ fb
    linarith only [eq,al,au,bl,bu]

#print axioms candidate_on_side
#print axioms extremal_prefix_iff_five
end MinkowskiSeparation.MixedGrowth

