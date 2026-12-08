import LargestTwoExceptions
open private FourthKernel.Tail.sum_shape from TailPairing
namespace FourthKernel.Tail
open Finset OMA.S_oeis_a121571

theorem low_choices {s:Finset ℕ} {n:ℕ} (pr:∀ p∈s,p.Prime) (sum:n=∑ p∈s,p^4)
    (cap:n≤340250525752) (lo:109≤n%240) (hi:n%240≤144) : 3∈s ∧ 5∉s := by
  obtain ⟨k,u,bound,eq⟩:=FourthKernel.Tail.sum_shape pr sum cap
  split at eq <;> split at eq <;> split at eq <;> first | tauto | omega

theorem high_choices {s:Finset ℕ} {n:ℕ} (pr:∀ p∈s,p.Prime) (sum:n=∑ p∈s,p^4)
    (cap:n≤340250525752) (lo:173≤n%240) (hi:n%240≤208) : 5∈s ∧ 3∉s := by
  obtain ⟨k,u,bound,eq⟩:=FourthKernel.Tail.sum_shape pr sum cap
  split at eq <;> split at eq <;> split at eq <;> first | tauto | omega

theorem exchange_prime {s:Finset ℕ} {p q:ℕ} (pr:∀ a∈s,a.Prime)
    (inside:p∈s) (outside:q∉s) (qp:q.Prime) :
    (∀ a∈insert q (s.erase p),a.Prime) ∧
      (∑ a∈insert q (s.erase p),a^4)+p^4=(∑ a∈s,a^4)+q^4 := by
  constructor
  · intro a h
    rcases mem_insert.mp h with rfl|mem
    · exact qp
    · exact pr a (mem_of_mem_erase mem)
  · rw [sum_insert (fun h=>outside (mem_of_mem_erase h))]
    have restore:=Finset.add_sum_erase s (fun a:ℕ=>a^4) inside
    omega

theorem finite_exchange {n:ℕ} (lo:109≤n%240) (hi:n%240≤144) (cap:n+544≤340250525752) :
    Rep n ↔ Rep (n+544) := by
  constructor
  · rintro ⟨s,pr,sum⟩
    obtain ⟨yes,no⟩:=low_choices pr sum (by omega) lo hi
    obtain ⟨q,v⟩:=exchange_prime pr yes no (by decide)
    exact ⟨insert 5 (s.erase 3),q,by norm_num at v;omega⟩
  · rintro ⟨s,pr,sum⟩
    obtain ⟨yes,no⟩:=high_choices pr sum cap (by omega) (by omega)
    obtain ⟨q,v⟩:=exchange_prime pr yes no (by decide)
    exact ⟨insert 3 (s.erase 5),q,by norm_num at v;omega⟩

theorem above_penultimate {n:ℕ} (low:340250525127 < n) (res:n%240≠232) : Rep n := by
  by_contra missing
  rcases (largest_two low.le).mp missing with eq|eq <;> omega

theorem translate_544 {n:ℕ} (lo:109≤n%240) (hi:n%240≤144) : Rep n ↔ Rep (n+544) := by
  by_cases cap:n+544≤340250525752
  · exact finite_exchange lo hi cap
  · exact iff_of_true (above_penultimate (by omega) (by omega)) (NoePrior.upper _ (by omega))

theorem translate_625 {n:ℕ} (lo:78≤n%240) (hi:n%240≤94) : Rep n ↔ Rep (n+625) := by
  by_cases cap:n+625≤340250525752
  · exact paired lo hi cap
  · exact iff_of_true (above_penultimate (by omega) (by omega)) (NoePrior.upper _ (by omega))

theorem low_exceptions {n:ℕ} (range:(173≤n ∧ n≤208) ∨ (223≤n ∧ n≤239) ∨
    (413≤n ∧ n≤448) ∨ (463≤n ∧ n≤479)) : ¬Rep n := by
  rintro ⟨s,pr,sum⟩
  have small (p:ℕ) (h:p∈s) : p≤3:=by
    by_contra! big
    have p5:5≤p:=by
      have no:p≠4:=by rintro rfl;exact (by decide : ¬Nat.Prime 4) (pr 4 h)
      omega
    have one:p^4 ≤ ∑ a∈s,a^4:=single_le_sum (f:=fun a:ℕ=>a^4) (fun _ _=>Nat.zero_le _) h
    have large:=Nat.pow_le_pow_left p5 4
    omega
  have sub:s⊆{2,3}:=by
    intro p h
    have upper:=small p h
    have lower:=(pr p h).two_le
    simp;omega
  have le:∑ p∈s,p^4≤∑ p∈({2,3}:Finset ℕ),p^4:=sum_le_sum_of_subset sub
  have val:(∑ p∈({2,3}:Finset ℕ),p^4)=97:=by decide
  omega

theorem exceptions_544 {r:ℕ} (lo:109≤r) (hi:r≤144) (j:ℕ) :
    ¬Rep (240*j+(r+64)) ↔ j<2 ∨ (2≤j ∧ ¬Rep (240*(j-2)+r)) := by
  by_cases small:j<2
  · have low:¬Rep (240*j+(r+64)):=low_exceptions (by omega)
    tauto
  · have z:(240*(j-2)+r)%240=r:=by omega
    have v:=translate_544 (n:=240*(j-2)+r) (by omega) (by omega)
    rw [show 240*(j-2)+r+544=240*j+(r+64) by omega] at v
    have ge:2≤j:=by omega
    tauto

theorem exceptions_625 {r:ℕ} (lo:78≤r) (hi:r≤94) (j:ℕ) :
    ¬Rep (240*j+(r+145)) ↔ j<2 ∨ (2≤j ∧ ¬Rep (240*(j-2)+r)) := by
  by_cases small:j<2
  · have low:¬Rep (240*j+(r+145)):=low_exceptions (by omega)
    tauto
  · have z:(240*(j-2)+r)%240=r:=by omega
    have v:=translate_625 (n:=240*(j-2)+r) (by omega) (by omega)
    rw [show 240*(j-2)+r+625=240*j+(r+145) by omega] at v
    have ge:2≤j:=by omega
    tauto

#print axioms low_choices
#print axioms high_choices
#print axioms translate_544
#print axioms translate_625
#print axioms exceptions_544
#print axioms exceptions_625
end FourthKernel.Tail

