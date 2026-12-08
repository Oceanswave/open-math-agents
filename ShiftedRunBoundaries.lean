import RunBoundaryWords
import SmallPrimeTranslations
namespace FourthKernel.RunStatistics
open FourthKernel.Tail FourthKernel.Moments FourthKernel.ResidueCensus PrimeFourthUniversal
open Finset OMA.S_oeis_a121571

theorem starts_as_difference {r:ℕ} (fit:r+1<240):
    (classStarts (r+1)).card=((exceptionIndices (r+1)) \ (exceptionIndices r)).card:=by
  classical
  have eq:classStarts (r+1)=((exceptionIndices (r+1)) \ (exceptionIndices r)).image (fun q=>240*q+(r+1)):=by
    ext n
    simp only [classStarts,mem_filter,mem_image,mem_sdiff,mem_all_exception,not_not]
    constructor
    · rintro ⟨col,prev⟩
      obtain ⟨q,mem,rfl⟩:=mem_image.mp col
      exact ⟨q,⟨mem,fun no=>(mem_exception_indices.mp no) (by simpa only [show 240*q+(r+1)-1=240*q+r by omega] using prev)⟩,rfl⟩
    · rintro ⟨q,⟨mem,prev⟩,rfl⟩
      exact ⟨mem_image.mpr ⟨q,mem,rfl⟩,by rw [show 240*q+(r+1)-1=240*q+r by omega];by_contra no;exact prev (mem_exception_indices.mpr no)⟩
  rw [eq,card_image_of_injOn (fun a _ b _ h=>by omega)]

theorem starts_balance {r:ℕ} (fit:r+1<240):
    (classStarts (r+1)).card+totals[r]! = ((exceptionIndices r) \ (exceptionIndices (r+1))).card+totals[r+1]!:=by
  rw [starts_as_difference fit,←cardinal_for_moment r (by omega),←cardinal_for_moment _ fit,
    card_sdiff_add_card,card_sdiff_add_card,union_comm]

private theorem translated_difference {s t r k:ℕ}
    (left:∀ j:ℕ,¬Rep (240*j+s) ↔ j<2 ∨ 2≤j ∧ ¬Rep (240*(j-2)+r))
    (right:∀ j:ℕ,¬Rep (240*j+t) ↔ j<2 ∨ 2≤j ∧ ¬Rep (240*(j-2)+k)):
    (exceptionIndices s \ exceptionIndices t)=(exceptionIndices r \ exceptionIndices k).image (·+2):=by
  ext j
  simp only [mem_sdiff,mem_image,mem_exception_indices,left,right]
  constructor
  · rintro ⟨hl,hr⟩
    have hi:2≤j:=by by_contra! small;exact hr (Or.inl small)
    exact ⟨j-2,⟨(hl.resolve_left (by omega)).2,fun h=>hr (Or.inr ⟨hi,h⟩)⟩,by omega⟩
  · rintro ⟨v,⟨a,b⟩,rfl⟩
    simp only [Nat.add_sub_cancel] at *
    exact ⟨Or.inr ⟨by omega,a⟩,fun h=>b (h.resolve_left (by omega)).2⟩

theorem starts_translate_544 {r:ℕ} (lo:109≤r) (hi:r+1≤144):
    (classStarts (r+1+64)).card=(classStarts (r+1)).card:=by
  rw [show r+1+64=(r+64)+1 by omega,starts_as_difference (by omega),starts_as_difference (by omega),
    show r+64+1=r+1+64 by omega,translated_difference (exceptions_544 (by omega) hi) (exceptions_544 lo (by omega)),
    card_image_of_injOn (fun a _ b _ eq=>by omega)]

theorem starts_translate_625 {r:ℕ} (lo:78≤r) (hi:r+1≤94):
    (classStarts (r+1+145)).card=(classStarts (r+1)).card:=by
  rw [show r+1+145=(r+145)+1 by omega,starts_as_difference (by omega),starts_as_difference (by omega),
    show r+145+1=r+1+145 by omega,translated_difference (exceptions_625 (by omega) hi) (exceptions_625 lo (by omega)),
    card_image_of_injOn (fun a _ b _ eq=>by omega)]

#print axioms starts_as_difference
#print axioms starts_balance
#print axioms starts_translate_544
#print axioms starts_translate_625
end FourthKernel.RunStatistics

