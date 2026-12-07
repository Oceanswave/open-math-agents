import ForcedFareyPrefix
import SingleTestEquivalence
import OrbitDenominators
open private MinkowskiSeparation.Bisection.within from SignedHeightBound
open private MinkowskiSeparation.Bisection.smaller from SingleForkTest
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820

noncomputable def dyadicMiddle (n:ℕ):ℝ:=((2*(path n).j+1:ℕ):ℝ)/(2:ℝ)^(17+n)

theorem midpoint_order {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) (n:ℕ):
    (x ≤ medPoint n ∧ medPoint n ≤ dyadicMiddle n) ∨
    (dyadicMiddle n ≤ medPoint n ∧ medPoint n ≤ x):=by
  let s:=path n
  have inside:=MinkowskiSeparation.Bisection.within hf fx (n+1) (hx (n+1))
  have sub:insideFarey (if takeLeft s then s.left else s.right) x:=inside
  have bp:0 < s.b:=by
    have h:((s.b:ℤ))=(registers n).1:=congrArg Prod.fst (encode_path n)
    exact_mod_cast (h.trans_gt (den_positive n).1)
  have dp:0 < (s.b:ℝ)+s.d:=add_pos_of_pos_of_nonneg (by exact_mod_cast bp) (Nat.cast_nonneg _)
  have ms:s.m=2^(16+n):=congrArg Box.m (shape n).1
  have powid:(2:ℝ)^(17+n)=2*(s.m:ℝ):=by
    rw [ms,show 17+n=(16+n)+1 by omega,pow_succ];push_cast;ring
  have test:takeLeft s ↔ medPoint n ≤ dyadicMiddle n:=by
    change 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d) ↔
      ((s.a:ℝ)+s.c)/((s.b:ℝ)+s.d) ≤ ((2*s.j+1:ℕ):ℝ)/(2:ℝ)^(17+n)
    rw [div_le_div_iff₀ dp (by positivity),powid,mul_comm ((s.a:ℝ)+s.c)]
    exact_mod_cast Iff.rfl
  by_cases side:takeLeft s
  · refine Or.inl ⟨(le_div_iff₀ dp).mpr ?_,test.mp side⟩
    rw [if_pos side] at sub
    simpa only [Box.left,Nat.cast_add] using sub.2
  · refine Or.inr ⟨le_of_lt (lt_of_not_ge (fun h=>side (test.mpr h))), (div_le_iff₀ dp).mpr ?_⟩
    rw [if_neg side] at sub
    simpa only [Box.right,Nat.cast_add] using sub.1

theorem midpoint_height (n:ℕ):0 < medDen n ∧ medDen n < 2^(17+n) ∧
    medDen n ≤ Nat.fib ((17+n)+2):=by
  have bcast:((path n).b:ℤ)=(registers n).1:=congrArg Prod.fst (encode_path n)
  have dcast:((path n).d:ℤ)=(registers n).2.1:=congrArg (fun s:Registers=>s.2.1) (encode_path n)
  obtain ⟨b,d⟩:=MinkowskiSeparation.Bisection.smaller n
  obtain ⟨bp,dp⟩:=den_positive n
  rw [←bcast] at b bp
  rw [←dcast] at d dp
  have denid:medDen n=(path n).b+(path n).d:=rfl
  rw [denid]
  refine ⟨by omega,?_,?_⟩
  · rw [show 17+n=(16+n)+1 by omega,pow_succ]
    exact_mod_cast (show ((path n).b:ℤ)+(path n).d < 2^(16+n)*2 by omega)
  · have eq:=(shape n).1
    let j:=(path n).j
    have denEq:(path n).b+(path n).d=(vertex (16+n) j).2+(vertex (16+n) (j+1)).2:=
      congrArg (fun s:Box=>s.b+s.d) eq
    rw [denEq,show 17+n+2=16+n+3 by omega]
    exact (Orbit.fib_mesh (16+n) j).2.2

theorem midpoint_rational_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) (n:ℕ):
    1/(((17+2*(17+n)+Nat.log 2 ((17+n)+1):ℕ):ℝ)*(medDen n:ℝ)^2) ≤ |x-dyadicMiddle n|:=by
  obtain ⟨dp,cap,_⟩:=midpoint_height n
  have gap:=canonical_separation hf fx hx ((path n).a+(path n).c) (medDen n) (17+n) dp cap
  have eq:(((path n).a+(path n).c:ℕ):ℝ)/(medDen n:ℝ)=medPoint n:=by simp only [medPoint,medDen,Nat.cast_add]
  rw [eq] at gap
  apply gap.trans
  rcases midpoint_order hf fx hx n with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))];linarith only [h.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))];linarith only [h.1]

#print axioms midpoint_order
#print axioms midpoint_rational_gap
end MinkowskiSeparation.Bisection

