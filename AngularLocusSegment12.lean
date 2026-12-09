import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((37367789/43779088),(.exclude (rewindRoute 49 37453223199776 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((45164237/52913195),(.exclude (rewindRoute 49 37453223199776 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((52960685/62047302),(.exclude (rewindRoute 49 37453223199776 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((60757133/71181409),(.exclude (rewindRoute 49 37453223199776 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((68553581/80315516),(.exclude (rewindRoute 54 9044652477940768 (.probe [] (.lin 2 0 3) (.lin 1 0 4))))),
  ((7796448/9134107),(.exclude (rewindRoute 54 37453223199776 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((32800243/38427875),(.exclude (rewindRoute 50 1057800013775904 (.cut false (.lin 0 2 4) .emptyL)))),
  ((25003795/29293768),(.exclude (rewindRoute 50 494850060354592 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((17207347/20159661),(.exclude (rewindRoute 49 213375083643936 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((61032940/71504537),(.exclude (rewindRoute 51 2042962432263200 (.cut false (.lin 0 2 4) .emptyL)))),
  ((43825593/51344876),(.exclude (rewindRoute 51 917062525420576 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((70443839/82530091),(.exclude (rewindRoute 51 1480012478841888 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((26618246/31185215),(.exclude (rewindRoute 51 354112571999264 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((89265637/104581199),(.exclude (rewindRoute 52 4013287269237792 (.cut false (.lin 0 2 4) .emptyL)))),
  ((62647391/73395984),(.exclude (rewindRoute 52 1761487455552544 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((98676536/115606753),(.exclude (rewindRoute 52 2887387362395168 (.probe [true] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (29571341/34644981) (98676536/115606753)=true:=by decide +kernel
theorem locusSegment12 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((29571341/34644981):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((98676536/115606753):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (29571341/34644981) (98676536/115606753) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
