import ExceptionBandRecursion
namespace FourthKernel.ExceptionRuns
open Finset

theorem covered_append_iff {g h:List Band} {n:ℕ}:covered (g++h) n ↔ covered g n ∨ covered h n:=by
  constructor
  · rintro ⟨I,hm,lo,hi⟩
    rcases List.mem_append.mp hm with a|a
    · exact Or.inl ⟨I,a,lo,hi⟩
    · exact Or.inr ⟨I,a,lo,hi⟩
  · rintro (⟨I,h,lo,hi⟩|⟨I,h,lo,hi⟩)
    · exact ⟨I,List.mem_append_left _ h,lo,hi⟩
    · exact ⟨I,List.mem_append_right _ h,lo,hi⟩

theorem covered_translate {g:List Band} {n W:ℕ}:
    covered (g.map fun I=>(I.1+W,I.2+W)) n ↔ W≤n ∧ covered g (n-W):=by
  constructor
  · rintro ⟨I,m,lo,hi⟩
    obtain ⟨J,hm,rfl⟩:=List.mem_map.mp m
    dsimp at lo hi;exact ⟨by omega,J,hm,by omega,by omega⟩
  · rintro ⟨wn,J,hm,lo,hi⟩
    exact ⟨(J.1+W,J.2+W),List.mem_map.mpr ⟨J,hm,rfl⟩,by dsimp;omega,by dsimp;omega⟩

theorem band_semantics {d:ℕ} (dp:0<d) (ps:List ℕ) (nd:ps.Nodup) (n:ℕ):
    covered (bands d ps) n ↔ n≤weight ps ∧ avoids ps d n:=by
  induction ps generalizing n with
  | nil=>
    constructor
    · simp [bands,covered]
    · rintro ⟨le,emp⟩
      have eq:n=0:=by simpa [weight] using le
      exact False.elim (emp ∅ (by simp) (by simp [eq]) (by simpa [eq] using dp))
  | cons p ps ih=>
    obtain ⟨fresh,nodup⟩:=List.nodup_cons.mp nd
    unfold bands
    rw [covered_meet,covered_append_iff,covered_append_iff,covered_translate,ih nodup,ih nodup,avoids_cons_iff fresh]
    have mid:covered (if d≤p^4 then [(0,p^4-d)] else []) n ↔ n+d≤p^4:=by
      split <;> simp [covered] <;> omega
    rw [mid]
    simp only [covered,List.mem_singleton,exists_eq_left,weight,List.map_cons,List.sum_cons]
    have large (h:weight ps<n):avoids ps d n:=by
      intro s hs lo hi
      exact h.not_ge (lo.trans (subset_mass ps s hs))
    change ((n≤weight ps ∧ avoids ps d n ∨ weight ps+1≤n ∧ n≤weight ps+p^4) ∧
      (n+d≤p^4 ∨ p^4≤n ∧ (n-p^4≤weight ps ∧ avoids ps d (n-p^4)))) ↔
      n≤p^4+weight ps ∧ avoids ps d n ∧ (n+d≤p^4 ∨ p^4≤n ∧ avoids ps d (n-p^4))
    constructor
    · rintro ⟨(⟨le,a⟩|⟨gt,le⟩),h⟩
      · exact ⟨by omega,a,by tauto⟩
      · exact ⟨by omega,large (by omega),by tauto⟩
    · rintro ⟨le,a,b⟩
      constructor
      · by_cases low:n≤weight ps
        · exact Or.inl ⟨low,a⟩
        · exact Or.inr ⟨by omega,by omega⟩
      · rcases b with z|⟨z,h⟩
        · exact Or.inl z
        · exact Or.inr ⟨z,by omega,h⟩

#print axioms band_semantics
end FourthKernel.ExceptionRuns
