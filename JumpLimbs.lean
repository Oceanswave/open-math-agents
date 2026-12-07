import RationalJumpWord
namespace MinkowskiSeparation.Jump
def limbs (parts:List ℕ) := parts.foldl (fun n d=>(n <<< 8192)+d) 0
def chain : List Word→Word
  | []=>unit
  | w::ws=>w.merge (chain ws)
theorem chain_valid {ws:List Word} (all:∀ w∈ws,w.Valid) : (chain ws).Valid := by
  induction ws with
  | nil=>intro s hs;simpa [chain,unit,Word.act] using hs
  | cons w ws ih=>
    exact merge_valid (all w (by simp)) (ih (fun v hv=>all v (by simp [hv]))) rfl
end MinkowskiSeparation.Jump

