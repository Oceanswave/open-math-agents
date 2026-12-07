import QuadraticFareyStates
namespace MinkowskiSeparation.Quadratic
open Set OMA.S_oeis_a048820
private theorem state_repeat {q:Form} {f:ℝ→ℝ} {x:ℝ} {N:ℕ} {Q:ℕ→Form} {j:ℕ→ℕ} {t:ℕ→ℝ}
    (runs:∀ n:ℕ,State q (Q n) f x (N+n) (j n) (t n)) :
    ∃ i k:ℕ,i≠k ∧ t i=t k:=by
  let I:=Icc (-disc q) (disc q)
  have box (n:ℕ) : (Q n).l∈I ∧ (Q n).e∈I ∧ (Q n).r∈I:=by
    obtain ⟨discEq,sg,_⟩:=runs n
    have b:=bounded_coefficients sg
    rw [discEq] at b
    exact ⟨⟨b.1,b.2.1⟩,⟨b.2.2.1,b.2.2.2.1⟩,b.2.2.2.2⟩
  let pack (n:ℕ) : I×I×I:=⟨⟨_,(box n).1⟩,⟨_,(box n).2.1⟩,⟨_,(box n).2.2⟩⟩
  obtain ⟨i,k,ne,eq⟩:=Finite.exists_ne_map_eq_of_infinite pack
  have l : (Q i).l=(Q k).l:=congrArg (fun z:I×I×I=>z.1.val) eq
  have e : (Q i).e=(Q k).e:=congrArg (fun z:I×I×I=>z.2.1.val) eq
  have r : (Q i).r=(Q k).r:=congrArg (fun z:I×I×I=>z.2.2.val) eq
  have fields (u v:Form) (hl:u.l=v.l) (he:u.e=v.e) (hr:u.r=v.r) : u=v:=by cases u;cases v;simp_all
  have same:=fields _ _ l e r
  obtain ⟨_,sg,mi,fi,_⟩:=runs i
  obtain ⟨_,_,mk,fk,_⟩:=runs k
  rw [←same] at fk
  have a:0<1-t i:=sub_pos.mpr mi.2
  have b:0<1-t k:=sub_pos.mpr mk.2
  have equal:=positive_root_unique sg (div_pos mi.1 a) (div_pos mk.1 b) fi fk
  have prod:=(div_eq_div_iff a.ne' b.ne').mp equal
  exact ⟨i,k,ne,by linarith only [prod]⟩

theorem quadratic_image_rational {q:Form} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (irr:Irrational x) (lead:q.l≠0) (fx:valR q x 1=0) :
    ∃ v:ℚ,f x=(v:ℝ):=by
  obtain ⟨N,tail⟩:=finite_states hf hx irr lead fx
  have alln (n:ℕ) := tail (N+n) (by omega)
  choose Q j t states using alln
  obtain ⟨i,k,ne,same⟩:=state_repeat states
  have vi:=(states i).2.2.2.2
  have vk:=(states k).2.2.2.2
  rw [same] at vi
  have different : (2:ℕ)^(N+i)≠2^(N+k):=by
    intro eq;have h:=(Nat.pow_right_injective (by decide : 2≤2)) eq;omega
  have nonzero : (2:ℝ)^(N+i)-2^(N+k)≠0:=sub_ne_zero.mpr (by exact_mod_cast different)
  refine ⟨((j i:ℚ)-j k)/((2:ℚ)^(N+i)-2^(N+k)),?_⟩
  push_cast
  apply (eq_div_iff nonzero).mpr
  linarith only [vi,vk]

theorem no_quadratic_lower_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Ioo (0:ℝ) (1/2)) (fixed:f x=x) (a b c:ℤ) (lead:a≠0) :
    (a:ℝ)*x^2+(b:ℝ)*x+c≠0:=by
  intro hit
  have irr:=MinkowskiLocalSlopes.Mesh.Orbit.left_irrational hf hx fixed
  let q:Form:=⟨a,b,c⟩
  have root:valR q x 1=0:=by simpa [valR,q] using hit
  obtain ⟨v,eq⟩:=quadratic_image_rational hf ⟨hx.1.le,by linarith [hx.2]⟩ irr (q:=q) lead root
  exact irr ⟨v,eq.symm.trans fixed⟩
#print axioms quadratic_image_rational
#print axioms no_quadratic_lower_fixed
end MinkowskiSeparation.Quadratic
