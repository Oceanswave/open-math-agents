import Mathlib
namespace MinkowskiSeparation.ChainCover
open Set
variable {α β:Type*} [DecidableEq α] [LinearOrder β]

def walk (vertex height:α→β):List α→β→β→Prop
  | [],x,y=>x<y
  | a::cs,x,y=>x<vertex a ∧ walk vertex height cs (height a) y

omit [DecidableEq α] in
theorem walk_covers {v h:α→β} {cs:List α} {x y:β} (valid:walk v h cs x y)
    (t:β) (mem:t∈Icc y x):∃a∈cs,h a<t ∧ t<v a:=by
  induction cs generalizing x with
  | nil=>exact (not_lt_of_ge (mem.1.trans mem.2) valid).elim
  | cons a cs ih=>
    by_cases small:h a<t
    · exact ⟨a,List.mem_cons_self,small,mem.2.trans_lt valid.1⟩
    · obtain ⟨b,in_,pair⟩:=ih valid.2 ⟨mem.1,le_of_not_gt small⟩
      exact ⟨b,List.mem_cons_of_mem a in_,pair⟩

theorem cover_walk (v h:α→β) (S:Finset α) (x y:β)
    (cover:∀t∈Icc y x,∃a∈S,h a<t ∧ t<v a):
    ∃cs:List α,cs.Nodup ∧ cs.length≤S.card ∧ (∀a∈cs,a∈S) ∧ walk v h cs x y:=by
  by_cases done:x<y
  · exact ⟨[],by simp,by simp,by simp,done⟩
  obtain ⟨a,ha,down,above⟩:=cover x ⟨le_of_not_gt done,le_rfl⟩
  have short:∀t∈Icc y (h a),∃b∈S.erase a,h b<t ∧ t<v b:=by
    intro t ht
    obtain ⟨b,hb,lo,hi⟩:=cover t ⟨ht.1,ht.2.trans down.le⟩
    have ne:b≠a:=by rintro rfl;exact lo.not_ge ht.2
    exact ⟨b,Finset.mem_erase.mpr ⟨ne,hb⟩,lo,hi⟩
  obtain ⟨cs,nd,sz,support,rest⟩:=cover_walk v h (S.erase a) (h a) y short
  have card: (S.erase a).card<S.card:=Finset.card_erase_lt_of_mem ha
  have fresh:a∉cs:=fun gg=>Finset.notMem_erase a S (support a gg)
  refine ⟨a::cs,List.nodup_cons.mpr ⟨fresh,nd⟩,by simpa using (show cs.length+1≤S.card by omega),?_,above,rest⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|inside
  · exact ha
  · exact Finset.mem_of_mem_erase (support b inside)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem ha

theorem finite_cover_iff (v h:α→β) (S:Finset α) (x y:β):
    (∀t∈Icc y x,∃a∈S,h a<t ∧ t<v a) ↔
    ∃cs:List α,cs.Nodup ∧ cs.length≤S.card ∧ (∀a∈cs,a∈S) ∧ walk v h cs x y:=by
  refine ⟨cover_walk v h S x y,?_⟩
  rintro ⟨cs,_,_,support,ok⟩ t ht
  obtain ⟨a,mem,lo,hi⟩:=walk_covers ok t ht
  exact ⟨a,support a mem,lo,hi⟩
#print axioms finite_cover_iff
end MinkowskiSeparation.ChainCover
