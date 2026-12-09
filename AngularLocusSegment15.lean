import AngularLocusBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private def tiles:List (ℚ×AngleTile):=[
  ((264843816/310283831),(.exclude (rewindRoute 64 38353234427937824 (.cut true (.lin 2 0 3) (.lin 1 0 4))))),
  ((1114226207/1305397201),(.exclude (rewindRoute 60 1083188347977892896 (.cut false (.lin 0 2 4) .emptyL)))),
  ((849382391/995113370),(.exclude (rewindRoute 60 506727595674469408 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((584538575/684829539),(.exclude (rewindRoute 59 218497219522757664 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((1488771909/1744204786),(.exclude (rewindRoute 60 939073159902037024 (.probe [true,true] (.lin 0 2 4) .emptyL)))),
  ((904233334/1059375247),(.exclude (rewindRoute 60 362612407598613536 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2128161427/2493296202),(.exclude (rewindRoute 60 650842783750325280 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((3352089520/3927217157),(.exclude (rewindRoute 62 2956685792964019232 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((1223928093/1433920955),(.exclude (rewindRoute 62 650842783750325280 (.probe [false] (.lin 0 2 4) .emptyL)))),
  ((5215407131/6110229528),(.exclude (rewindRoute 64 17368204600549606432 (.cut false (.lin 0 2 4) .emptyL)))),
  ((3991479038/4676308573),(.exclude (rewindRoute 64 8144832563694830624 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((2767550945/3242387618),(.exclude (rewindRoute 63 3533146545267442720 (.probe [] (.lin 0 2 4) .emptyL)))),
  ((4311173797/5050854281),(.exclude (rewindRoute 63 5838989554481136672 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((5854796649/6859320944),(.exclude (rewindRoute 64 10450675572908524576 (.probe [true] (.lin 0 2 4) .emptyL)))),
  ((7398419501/8667787607),(.exclude (rewindRoute 65 19674047609763300384 (.probe [true,false] (.lin 0 2 4) .emptyL)))),
  ((8942042353/10476254270),(.exclude (rewindRoute 65 1227303536053748768 (.probe [false,false] (.lin 0 2 4) .emptyL))))]
private theorem run:chainCheck locusLower locusUpper tiles (2328743401/2728292602) (8942042353/10476254270)=true:=by decide +kernel
theorem locusSegment15 {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (L:((2328743401/2728292602):ℝ) ≤ θ b h s) (R:θ b h s ≤ ((8942042353/10476254270):ℝ)):(locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ):=by
  apply chain_localizes fl D tiles (2328743401/2728292602) (8942042353/10476254270) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using L) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using R) (by decide) run
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
