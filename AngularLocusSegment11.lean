import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((2953095/3459766),(.exclude (rewindRoute 45 6666897622048 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((10473736/12270745),(.exclude (rewindRoute 46 63841502266400 (.cut false (.lin 0 2 4) .emptyL)))),
  ((7520641/8810979),(.exclude (rewindRoute 46 28657130177568 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((12088187/14162192),(.exclude (rewindRoute 46 46249316221984 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((4567546/5351213),(.exclude (rewindRoute 46 11064944133152 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((15317089/17945086),(.exclude (rewindRoute 47 125414153421856 (.cut false (.lin 0 2 4) .emptyL)))),
  ((10749543/12593873),(.exclude (rewindRoute 47 55045409244192 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((16931540/19836533),(.exclude (rewindRoute 47 90229781333024 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((23113537/27079193),(.exclude (rewindRoute 48 160598525510688 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((29295534/34321853),(.exclude (rewindRoute 49 301336013866016 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((6181997/7242660),(.exclude (rewindRoute 48 19861037155360 (.probe [false,false] (.lin 0 2 4) .emptyL)))),
  ((26342439/30862087),(.exclude (rewindRoute 49 530034432443424 (.cut false (.lin 0 2 4) .emptyL)))),
  ((20160442/23619427),(.exclude (rewindRoute 49 248559455732768 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((13978445/16376767),(.exclude (rewindRoute 48 107821967377440 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((21774893/25510874),(.exclude (rewindRoute 48 178190711555104 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((29571341/34644981),(.exclude (rewindRoute 49 318928199910432 (.probe [true,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (7244834/8487851) (29571341/34644981)=true:=by decide +kernel
theorem locusSegment11 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((7244834/8487851):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((29571341/34644981):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (7244834/8487851) (29571341/34644981) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
