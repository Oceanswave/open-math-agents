import BoxCheck163
import BoxCheck178
import BoxCheck179
import BoxCheck180
import BoxCheck181
import BoxCheck182
import BoxCheck183
import BoxCheck184
import BoxCheck185
import BoxCheck186
import BoxCheck187
import BoxCheck188
import BoxCheck189
import BoxCheck190
import BoxCheck191
import BoxCheck192
import BoxCheck193
import BoxCheck194
import BoxCheck195
import BoxGlue10
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint704 : Cert ws 64 (⟨⟨-16777216,146800640,268435456,41943040⟩,⟨-12582912,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d leaf718 leaf719
theorem joint705 : Cert ws 64 (⟨⟨-16777216,142606336,268435456,41943040⟩,⟨-12582912,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b leaf717 joint704
theorem joint706 : Cert ws 64 (⟨⟨-12582912,142606336,268435456,41943040⟩,⟨-8388608,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b leaf720 leaf721
theorem joint707 : Cert ws 64 (⟨⟨-16777216,142606336,268435456,41943040⟩,⟨-8388608,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a joint705 joint706
theorem joint708 : Cert ws 64 (⟨⟨-16777216,142606336,268435456,33554432⟩,⟨-8388608,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d joint703 joint707
theorem joint709 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,33554432⟩,⟨-8388608,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b leaf713 joint708
theorem joint710 : Cert ws 64 (⟨⟨-4194304,134217728,268435456,33554432⟩,⟨0,142606336,268435456,41943040⟩⟩ : Region) (List.range 256) := divideCert .b leaf723 leaf724
theorem joint711 : Cert ws 64 (⟨⟨-8388608,134217728,268435456,33554432⟩,⟨0,142606336,268435456,41943040⟩⟩ : Region) (List.range 256) := divideCert .a leaf722 joint710
theorem joint712 : Cert ws 64 (⟨⟨-8388608,134217728,268435456,33554432⟩,⟨0,142606336,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d joint711 leaf725
theorem joint713 : Cert ws 64 (⟨⟨-8388608,142606336,268435456,41943040⟩,⟨0,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a leaf727 leaf728
theorem joint714 : Cert ws 64 (⟨⟨-8388608,142606336,268435456,33554432⟩,⟨0,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d leaf726 joint713
theorem joint715 : Cert ws 64 (⟨⟨-8388608,134217728,268435456,33554432⟩,⟨0,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b joint712 joint714
theorem joint716 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,33554432⟩,⟨0,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a joint709 joint715
theorem joint717 : Cert ws 64 (⟨⟨-8388608,142606336,268435456,50331648⟩,⟨0,150994944,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .a leaf731 leaf732
theorem joint718 : Cert ws 64 (⟨⟨-8388608,142606336,268435456,50331648⟩,⟨0,150994944,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint717 leaf733
theorem joint719 : Cert ws 64 (⟨⟨-8388608,134217728,268435456,50331648⟩,⟨0,150994944,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b leaf730 joint718
theorem joint720 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,50331648⟩,⟨0,150994944,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf729 joint719
theorem joint721 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,33554432⟩,⟨0,150994944,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint716 joint720
theorem joint722 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,41943040⟩,⟨-12582912,155189248,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d leaf735 leaf736
theorem joint723 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,41943040⟩,⟨-12582912,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b joint722 leaf737
theorem joint724 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,41943040⟩,⟨-8388608,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a joint723 leaf738
theorem joint725 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,33554432⟩,⟨-8388608,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d leaf734 joint724
theorem joint726 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,33554432⟩,⟨-8388608,167772160,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b joint725 leaf739
theorem joint727 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,33554432⟩,⟨0,167772160,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a joint726 leaf740
theorem joint728 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,50331648⟩,⟨-12582912,159383552,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .b leaf741 leaf742
theorem joint729 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,50331648⟩,⟨-8388608,159383552,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .a joint728 leaf743
theorem joint730 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,50331648⟩,⟨-8388608,159383552,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint729 leaf744
theorem joint731 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,50331648⟩,⟨-8388608,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint730 leaf745
theorem joint732 : Cert ws 64 (⟨⟨-8388608,150994944,268435456,50331648⟩,⟨0,159383552,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d leaf746 leaf747
theorem joint733 : Cert ws 64 (⟨⟨-8388608,150994944,268435456,50331648⟩,⟨0,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint732 leaf748
theorem joint734 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,50331648⟩,⟨0,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint731 joint733
theorem joint735 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,33554432⟩,⟨0,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint727 joint734
theorem joint736 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,33554432⟩,⟨0,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint721 joint735
theorem joint737 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,33554432⟩,⟨0,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint701 joint736
theorem joint738 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,0⟩,⟨0,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint654 joint737
theorem joint739 : Cert ws 64 (⟨⟨-33554432,197132288,268435456,0⟩,⟨-29360128,201326592,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf752 leaf753
theorem joint740 : Cert ws 64 (⟨⟨-33554432,192937984,268435456,0⟩,⟨-29360128,201326592,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b leaf751 joint739
theorem joint741 : Cert ws 64 (⟨⟨-33554432,192937984,268435456,0⟩,⟨-25165824,201326592,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a joint740 leaf754
theorem joint742 : Cert ws 64 (⟨⟨-33554432,192937984,268435456,0⟩,⟨-25165824,201326592,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint741 leaf755
theorem joint743 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,0⟩,⟨-25165824,201326592,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf750 joint742
theorem joint744 : Cert ws 64 (⟨⟨-33554432,184549376,268435456,0⟩,⟨-16777216,201326592,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint743 leaf756
theorem joint745 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,0⟩,⟨-16777216,201326592,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf749 joint744
theorem joint746 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,0⟩,⟨0,201326592,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint745 leaf757
theorem joint747 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,62914560⟩,⟨-20971520,169869312,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf762 leaf763
theorem joint748 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,62914560⟩,⟨-20971520,171966464,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint747 leaf764
theorem joint749 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,58720256⟩,⟨-20971520,171966464,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d leaf761 joint748
theorem joint750 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,58720256⟩,⟨-20971520,176160768,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint749 leaf765
theorem joint751 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,58720256⟩,⟨-16777216,176160768,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint750 leaf766
theorem joint752 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,50331648⟩,⟨-16777216,176160768,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d leaf760 joint751
theorem joint753 : Cert ws 64 (⟨⟨-25165824,167772160,268435456,50331648⟩,⟨-16777216,184549376,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint752 leaf767
theorem joint754 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,50331648⟩,⟨-16777216,184549376,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf759 joint753
theorem joint755 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,33554432⟩,⟨-16777216,184549376,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d leaf758 joint754
theorem joint756 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,33554432⟩,⟨-16777216,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint755 leaf768
theorem joint757 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,33554432⟩,⟨0,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint756 leaf769
theorem joint758 : Cert ws 64 (⟨⟨-33554432,167772160,268435456,0⟩,⟨0,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint746 joint757
theorem joint759 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,0⟩,⟨0,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint738 joint758
theorem joint760 : Cert ws 64 (⟨⟨-67108864,134217728,268435456,0⟩,⟨0,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf652 joint759
theorem joint761 : Cert ws 64 (⟨⟨-67108864,167772160,268435456,67108864⟩,⟨-33554432,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf771 leaf772
theorem joint762 : Cert ws 64 (⟨⟨-67108864,134217728,268435456,67108864⟩,⟨-33554432,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf770 joint761
theorem joint763 : Cert ws 64 (⟨⟨-8388608,150994944,268435456,67108864⟩,⟨0,167772160,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .b leaf776 leaf777
theorem joint764 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,67108864⟩,⟨0,167772160,268435456,83886080⟩⟩ : Region) (List.range 256) := divideCert .a leaf775 joint763
theorem joint765 : Cert ws 64 (⟨⟨-8388608,159383552,268435456,83886080⟩,⟨0,167772160,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .d leaf780 leaf781
theorem joint766 : Cert ws 64 (⟨⟨-8388608,150994944,268435456,83886080⟩,⟨0,167772160,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .b leaf779 joint765
theorem joint767 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,83886080⟩,⟨0,167772160,268435456,100663296⟩⟩ : Region) (List.range 256) := divideCert .a leaf778 joint766
end MinkowskiProjective.Bounds.Eight
