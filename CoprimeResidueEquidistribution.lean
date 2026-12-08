import QuarticCoprimeLocalRates
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology

def primitiveMod (M x y:ℕ):Prop:=∀p:ℕ,p.Prime → p∣M → primitiveAt p x y

theorem primitive_mod_stable (M:ℕ):Stable M (primitiveMod M):=by
  intro x y u v eq eq'
  have same (p:ℕ) (dv:p∣M):primitiveAt p x y ↔ primitiveAt p u v:=
    not_congr (and_congr (eq.dvd_iff dv) (eq'.dvd_iff dv))
  exact ⟨fun h p prime dv=>(same p dv).mp (h p prime dv),fun h p prime dv=>(same p dv).mpr (h p prime dv)⟩

theorem primitive_mod_nonempty {M:ℕ} (mp:0 < M):0 < Nat.card (Census M (primitiveMod M)):=by
  have unit:primitiveMod M 1 0:=fun p prime _ h=>prime.not_dvd_one h.1
  have good:=((primitive_mod_stable M) (Nat.mod_modEq 1 M) (Nat.mod_modEq 0 M)).mpr unit
  letI : Nonempty (Census M (primitiveMod M)):=⟨⟨(⟨1%M,Nat.mod_lt _ mp⟩,⟨0%M,Nat.mod_lt _ mp⟩),good⟩⟩
  exact Nat.card_pos

noncomputable def primitiveResidueRate (M:ℕ) (P:ℕ→ℕ→Prop):ℝ:=
  (Nat.card (Census M (fun x y=>primitiveMod M x y ∧ P x y)):ℝ)/(Nat.card (Census M (primitiveMod M)):ℝ)

theorem coprime_residue_equidistribution {M:ℕ} (mp:0 < M) {P:ℕ→ℕ→Prop} (ps:Stable M P):
    Tendsto (conditionalFraction P) atTop (𝓝 (primitiveResidueRate M P)):=by
  classical
  let X:=fun x y=>primitiveMod M x y ∧ P x y
  let Y:=primitiveMod M
  have sy:Stable M Y:=primitive_mod_stable M
  have sx:Stable M X:=fun e j=>and_congr (sy e j) (ps e j)
  have yp:0 < (Nat.card (Census M Y):ℝ):=by exact_mod_cast primitive_mod_nonempty mp
  let emb:Census M X→Census M Y:=fun z=>⟨z.val,z.property.1⟩
  have inj:Function.Injective emb:=fun _ _ eq=>Subtype.ext (congrArg (fun z:Census M Y=>z.val) eq)
  apply primitive_sieve_limit _ (by unfold primitiveResidueRate;positivity)
  · apply (div_le_one yp).mpr
    exact_mod_cast Nat.card_le_card_of_injective emb inj
  intro B _
  let ts:=((range (B+1)).filter (fun p:ℕ=>p.Prime ∧ ¬p∣M)).toList
  have mem (p:ℕ):p∈ts ↔ p≤B ∧ p.Prime ∧ ¬p∣M:=by simp [ts]
  have prime:∀p∈ts,p.Prime:=fun p h=>((mem p).mp h).2.1
  let V:=sieveMod ts
  let Z:=cleanPattern (bare ts)
  have zst:Stable V Z:=by
    have h:Stable (sieveMod ((bare ts).map Prod.fst)) (cleanPattern (bare ts)):=clean_pattern_stable _
    rwa [bare_keys] at h
  have vp:0 < V:=prime_product_positive _ prime
  have cop (s:List ℕ) (good:∀p∈s,p.Prime ∧ ¬p∣M):M.Coprime (sieveMod s):=by
    induction s with
    | nil=>simp [sieveMod]
    | cons p s ih=>
      obtain ⟨hp,abs⟩:=good _ List.mem_cons_self
      exact Nat.Coprime.mul_right ((hp.coprime_iff_not_dvd.mpr abs).symm.pow_right _) (ih (fun q h=>good _ (List.mem_cons_of_mem _ h)))
  have cv:M.Coprime V:=cop ts (fun p h=>((mem p).mp h).2)
  have forY (x y:ℕ) (c:x.Coprime y):Y x y:=fun p hp _=>coprime_truncated c p p hp le_rfl
  have forZ (x y:ℕ) (c:x.Coprime y):Z x y:=(bare_clean ts x y).mpr (fun p h=>coprime_truncated c p p (prime _ h) le_rfl)
  have trunc (x y:ℕ) (hy:Y x y) (hz:Z x y):truncatedPrimitive B x y:=by
    intro p hp pb
    by_cases dv:p∣M
    · exact hy p hp dv
    · exact (bare_clean ts x y).mp hz p ((mem p).mpr ⟨pb,hp,dv⟩)
  let E:=fun x y=>X x y ∧ Z x y
  let F:=fun x y=>Y x y ∧ Z x y
  refine ⟨E,F,fun x y c h=>⟨⟨forY x y c,h⟩,forZ x y c⟩,fun x y h=>⟨trunc x y h.1.1 h.2,h.1.2⟩,
    fun x y c=>⟨forY x y c,forZ x y c⟩,fun x y h=>trunc x y h.1 h.2,?_⟩
  have le_:=positive_periodic_box_limit (mul_pos mp vp) (stable_and sx zst)
  have lf:=positive_periodic_box_limit (mul_pos mp vp) (stable_and sy zst)
  have lin:=le_.sub (lf.const_mul (primitiveResidueRate M P))
  have eq:pairFraction E (M*V)-primitiveResidueRate M P*pairFraction F (M*V)=0:=by
    unfold pairFraction
    rw [show Nat.card (Census (M*V) E)=_ from census_mul mp vp cv sx zst,
      show Nat.card (Census (M*V) F)=_ from census_mul mp vp cv sy zst]
    change _-((Nat.card (Census M X):ℝ)/(Nat.card (Census M Y):ℝ))*_=0
    push_cast;field_simp [yp.ne'];ring
  exact eq ▸ lin

#print axioms primitive_mod_nonempty
#print axioms coprime_residue_equidistribution
end PowerfulEuclid.EqualityCase

