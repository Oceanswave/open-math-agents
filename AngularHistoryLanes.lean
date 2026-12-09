import HistoricalReversalPacket
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def reversalBounds : List Inequality:=[⟨1,0,49/400⟩,⟨-1,0,-1/8⟩,⟨0,1,121/100⟩,⟨0,-1,-63/50⟩]

theorem reversalBounds_valid {v z M:ℝ} (B:ParameterBox v z M):∀row∈reversalBounds,row.holds z M:=by
  intro row mem
  simp only [reversalBounds,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> simp [Inequality.holds] <;>
    linarith only [B.massLow,B.massHigh,B.dispLow,B.dispHigh]

def rewindRoute:ℕ→ℕ→HistoryStep→HistoryStep
  | 0,_,step=>step
  | t+1,n,step=>if n%2=1 then .advance (rewindRoute t (n/2) step) .emptyR else .advance .emptyL (rewindRoute t (n/2) step)

inductive AngleTile where
  | exclude (step:HistoryStep)
  | retain
def AngleTile.check (lower upper a d:ℚ):AngleTile→Bool
  | .retain=>decide (lower ≤ a ∧ d ≤ upper)
  | .exclude step=>step.check (49/400) a d 82 1 ⟨1,-1,-1⟩ ⟨0,1,1⟩ reversalBounds

def chainCheck (l u:ℚ):List (ℚ×AngleTile)→ℚ→ℚ→Bool
  | [],a,d=>decide (a=d)
  | (m,w)::rest,a,d=>decide (a ≤ m ∧ m ≤ d) && w.check l u a m && chainCheck l u rest m d

theorem chain_localizes {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    {l u:ℚ} (rows:List (ℚ×AngleTile)) (a d:ℚ) (low:(a:ℝ) ≤ θ b h s) (high:θ b h s ≤ (d:ℝ))
    (nonempty:rows≠[]) (checked:chainCheck l u rows a d=true):
    (l:ℝ) ≤ θ b h s ∧ θ b h s ≤ (u:ℝ):=by
  induction rows generalizing a with
  | nil=>contradiction
  | cons pair rest ih=>
    obtain ⟨m,w⟩:=pair
    simp only [chainCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
    by_cases left:θ b h s ≤ (m:ℝ)
    · cases w with
      | retain=>
        have P:l ≤ a ∧ m ≤ u:=of_decide_eq_true checked.1.2
        exact ⟨(Rat.cast_le.mpr P.1).trans low,left.trans (Rat.cast_le.mpr P.2)⟩
      | exclude w=>
        have late:=reversal_frontier_20000000 D.packet.edge
        have H:=D.history fl 82 (by unfold level at late;omega)
        exact (history_sound (c:=49/400) low left (by linarith only [D.packet.box.dispLow]) (by linarith only [D.packet.box.massLow])
          w 82 1 ⟨1,-1,-1⟩ ⟨0,1,1⟩ reversalBounds (by simpa only [Rat.cast_div,Rat.cast_ofNat] using H)
          (reversalBounds_valid D.packet.box) checked.1.2).elim
    · have non:rest≠[]:=by
        rintro rfl
        have E:m=d:=of_decide_eq_true checked.2
        exact left (E ▸ high)
      exact ih m (le_of_not_ge left) non checked.2

#print axioms chain_localizes
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
