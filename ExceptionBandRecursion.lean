import ExactLongestExceptionRuns
namespace FourthKernel.ExceptionRuns
open Finset OMA.S_oeis_a121571

abbrev Band:=ℕ×ℕ
def covered (g:List Band) (n:ℕ):Prop:=∃I∈g,I.1≤n ∧ n≤I.2

def intersections (g h:List Band):List Band:=
  g.flatMap fun x=>h.filterMap fun y=>
    let a:=max x.1 y.1
    let b:=min x.2 y.2
    if a≤b then some (a,b) else none

theorem covered_meet {g h:List Band} {n:ℕ}:covered (intersections g h) n ↔ covered g n ∧ covered h n:=by
  constructor
  · rintro ⟨I,inside,lo,hi⟩
    obtain ⟨x,gx,hx⟩:=List.mem_flatMap.mp inside
    obtain ⟨y,hy,ok⟩:=List.mem_filterMap.mp hx
    dsimp at ok
    split at ok
    · cases ok
      exact ⟨⟨x,gx,(max_le_iff.mp lo).1,(le_min_iff.mp hi).1⟩,⟨y,hy,(max_le_iff.mp lo).2,(le_min_iff.mp hi).2⟩⟩
    · contradiction
  · rintro ⟨⟨x,gx,lx,hx⟩,⟨y,hy,ly,hy'⟩⟩
    have l:=max_le lx ly
    have h:=le_min hx hy'
    refine ⟨(max x.1 y.1,min x.2 y.2),List.mem_flatMap.mpr ⟨x,gx,List.mem_filterMap.mpr ⟨y,hy,?_⟩⟩,l,h⟩
    dsimp only;simp only [if_pos (l.trans h)]

def bands (d:ℕ):List ℕ→List Band
  | []=>[]
  | p::ps=>
    let S:=weight ps
    let W:=p^4
    let g:=bands d ps
    intersections (g++[(S+1,S+W)])
      ((if d≤W then [(0,W-d)] else [])++g.map (fun I=>(I.1+W,I.2+W)))

theorem subset_mass (ps:List ℕ) (s:Finset ℕ) (sub:∀q∈s,q∈ps):∑q∈s,q^4 ≤ weight ps:=by
  induction ps generalizing s with
  | nil=>have e:s=∅:=by simpa [Finset.eq_empty_iff_forall_notMem] using sub
         simp [e,weight]
  | cons p ps ih=>
    by_cases has:p∈s
    · have rem:=ih (s.erase p) (by
        intro q h
        exact (List.mem_cons.mp (sub q (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1)
      have add:=sum_erase_add (s:=s) (fun q:ℕ=>q^4) has
      simp only [weight,List.map_cons,List.sum_cons] at rem ⊢
      omega
    · have rem:=ih s (by
        intro q h
        rcases List.mem_cons.mp (sub q h) with e|m
        · exact (has (e ▸ h)).elim
        · exact m)
      simp only [weight,List.map_cons,List.sum_cons] at rem ⊢
      omega

theorem avoids_cons_iff {p n d:ℕ} {ps:List ℕ} (fresh:p∉ps):
    avoids (p::ps) d n ↔ avoids ps d n ∧
      (n+d≤p^4 ∨ p^4≤n ∧ avoids ps d (n-p^4)):=by
  constructor
  · intro empty
    refine ⟨fun s sub=>empty s (fun q h=>List.mem_cons_of_mem _ (sub q h)),?_⟩
    by_cases a:n+d≤p^4
    · exact Or.inl a
    have large:p^4≤n:=by
      by_contra! h
      exact empty {p} (by simp) (by simpa using h.le) (by simpa using lt_of_not_ge a)
    refine Or.inr ⟨large,?_⟩
    intro s sub lo hi
    have has:p∉s:=fun h=>fresh (sub p h)
    apply empty (insert p s)
    · intro q h;rcases mem_insert.mp h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub q h)
    · rw [sum_insert has];omega
    · rw [sum_insert has];omega
  · rintro ⟨left,right⟩ s sub lo hi
    by_cases has:p∈s
    · have add:=sum_erase_add (s:=s) (fun q:ℕ=>q^4) has
      rcases right with bound|⟨start,deny⟩
      · omega
      · apply deny (s.erase p)
        · intro q h
          exact (List.mem_cons.mp (sub q (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
        · omega
        · omega
    · apply left s _ lo hi
      intro q h
      rcases List.mem_cons.mp (sub q h) with e|m
      · exact (has (e ▸ h)).elim
      · exact m

#print axioms covered_meet
#print axioms avoids_cons_iff
end FourthKernel.ExceptionRuns
