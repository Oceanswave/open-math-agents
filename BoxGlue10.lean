import BoxCheck161
import BoxCheck162
import BoxCheck163
import BoxCheck164
import BoxCheck165
import BoxCheck166
import BoxCheck167
import BoxCheck168
import BoxCheck169
import BoxCheck170
import BoxCheck171
import BoxCheck172
import BoxCheck173
import BoxCheck174
import BoxCheck175
import BoxCheck176
import BoxCheck177
import BoxCheck178
import BoxCheck179
import BoxGlue9
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint640 : Cert ws 64 (⟨⟨-134217728,0,268435456,0⟩,⟨0,134217728,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint639 leaf647
theorem joint641 : Cert ws 64 (⟨⟨-134217728,201326592,268435456,67108864⟩,⟨-67108864,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf650 leaf651
theorem joint642 : Cert ws 64 (⟨⟨-134217728,201326592,268435456,0⟩,⟨-67108864,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf649 joint641
theorem joint643 : Cert ws 64 (⟨⟨-134217728,134217728,268435456,0⟩,⟨-67108864,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf648 joint642
theorem joint644 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,16777216⟩,⟨-16777216,150994944,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf654 leaf655
theorem joint645 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,0⟩,⟨-16777216,150994944,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d leaf653 joint644
theorem joint646 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,0⟩,⟨-16777216,167772160,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b joint645 leaf656
theorem joint647 : Cert ws 64 (⟨⟨-12582912,134217728,268435456,25165824⟩,⟨-8388608,142606336,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf660 leaf661
theorem joint648 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,25165824⟩,⟨-8388608,142606336,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf659 joint647
theorem joint649 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,16777216⟩,⟨-8388608,142606336,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d leaf658 joint648
theorem joint650 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,16777216⟩,⟨-8388608,150994944,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b joint649 leaf662
theorem joint651 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,16777216⟩,⟨0,150994944,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint650 leaf663
theorem joint652 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,0⟩,⟨0,150994944,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d leaf657 joint651
theorem joint653 : Cert ws 64 (⟨⟨-16777216,134217728,268435456,0⟩,⟨0,167772160,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b joint652 leaf664
theorem joint654 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,0⟩,⟨0,167772160,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint646 joint653
theorem joint655 : Cert ws 64 (⟨⟨-20971520,146800640,268435456,33554432⟩,⟨-16777216,150994944,268435456,41943040⟩⟩ : Region) (List.range 256) := divideCert .d leaf669 leaf670
theorem joint656 : Cert ws 64 (⟨⟨-25165824,146800640,268435456,33554432⟩,⟨-16777216,150994944,268435456,41943040⟩⟩ : Region) (List.range 256) := divideCert .a leaf668 joint655
theorem joint657 : Cert ws 64 (⟨⟨-25165824,142606336,268435456,33554432⟩,⟨-16777216,150994944,268435456,41943040⟩⟩ : Region) (List.range 256) := divideCert .b leaf667 joint656
theorem joint658 : Cert ws 64 (⟨⟨-25165824,142606336,268435456,33554432⟩,⟨-16777216,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d joint657 leaf671
theorem joint659 : Cert ws 64 (⟨⟨-33554432,142606336,268435456,33554432⟩,⟨-16777216,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a leaf666 joint658
theorem joint660 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,33554432⟩,⟨-16777216,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b leaf665 joint659
theorem joint661 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,33554432⟩,⟨-16777216,150994944,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint660 leaf672
theorem joint662 : Cert ws 64 (⟨⟨-20971520,150994944,268435456,41943040⟩,⟨-16777216,155189248,268435456,46137344⟩⟩ : Region) (List.range 256) := divideCert .b leaf676 leaf677
theorem joint663 : Cert ws 64 (⟨⟨-20971520,150994944,268435456,41943040⟩,⟨-16777216,155189248,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d joint662 leaf678
theorem joint664 : Cert ws 64 (⟨⟨-25165824,150994944,268435456,41943040⟩,⟨-16777216,155189248,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a leaf675 joint663
theorem joint665 : Cert ws 64 (⟨⟨-25165824,155189248,268435456,46137344⟩,⟨-20971520,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b leaf680 leaf681
theorem joint666 : Cert ws 64 (⟨⟨-25165824,155189248,268435456,41943040⟩,⟨-20971520,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d leaf679 joint665
theorem joint667 : Cert ws 64 (⟨⟨-25165824,155189248,268435456,41943040⟩,⟨-16777216,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a joint666 leaf682
theorem joint668 : Cert ws 64 (⟨⟨-25165824,150994944,268435456,41943040⟩,⟨-16777216,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b joint664 joint667
theorem joint669 : Cert ws 64 (⟨⟨-25165824,150994944,268435456,33554432⟩,⟨-16777216,159383552,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .d leaf674 joint668
theorem joint670 : Cert ws 64 (⟨⟨-25165824,150994944,268435456,33554432⟩,⟨-16777216,167772160,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .b joint669 leaf683
theorem joint671 : Cert ws 64 (⟨⟨-33554432,150994944,268435456,33554432⟩,⟨-16777216,167772160,268435456,50331648⟩⟩ : Region) (List.range 256) := divideCert .a leaf673 joint670
theorem joint672 : Cert ws 64 (⟨⟨-20971520,155189248,268435456,50331648⟩,⟨-16777216,159383552,268435456,54525952⟩⟩ : Region) (List.range 256) := divideCert .b leaf687 leaf688
theorem joint673 : Cert ws 64 (⟨⟨-20971520,155189248,268435456,50331648⟩,⟨-16777216,159383552,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .d joint672 leaf689
theorem joint674 : Cert ws 64 (⟨⟨-25165824,155189248,268435456,50331648⟩,⟨-16777216,159383552,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .a leaf686 joint673
theorem joint675 : Cert ws 64 (⟨⟨-25165824,150994944,268435456,50331648⟩,⟨-16777216,159383552,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .b leaf685 joint674
theorem joint676 : Cert ws 64 (⟨⟨-25165824,150994944,268435456,50331648⟩,⟨-16777216,159383552,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint675 leaf690
theorem joint677 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,50331648⟩,⟨-20971520,161480704,268435456,54525952⟩⟩ : Region) (List.range 256) := divideCert .a leaf691 leaf692
theorem joint678 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,50331648⟩,⟨-20971520,163577856,268435456,54525952⟩⟩ : Region) (List.range 256) := divideCert .b joint677 leaf693
theorem joint679 : Cert ws 64 (⟨⟨-23068672,161480704,268435456,54525952⟩,⟨-20971520,163577856,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .d leaf696 leaf697
theorem joint680 : Cert ws 64 (⟨⟨-25165824,161480704,268435456,54525952⟩,⟨-20971520,163577856,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .a leaf695 joint679
theorem joint681 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,54525952⟩,⟨-20971520,163577856,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .b leaf694 joint680
theorem joint682 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,50331648⟩,⟨-20971520,163577856,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .d joint678 joint681
theorem joint683 : Cert ws 64 (⟨⟨-25165824,163577856,268435456,54525952⟩,⟨-20971520,165675008,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .a leaf699 leaf700
theorem joint684 : Cert ws 64 (⟨⟨-25165824,163577856,268435456,54525952⟩,⟨-20971520,167772160,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .b joint683 leaf701
theorem joint685 : Cert ws 64 (⟨⟨-25165824,163577856,268435456,50331648⟩,⟨-20971520,167772160,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .d leaf698 joint684
theorem joint686 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,50331648⟩,⟨-20971520,167772160,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .b joint682 joint685
theorem joint687 : Cert ws 64 (⟨⟨-20971520,159383552,268435456,54525952⟩,⟨-16777216,163577856,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .b leaf703 leaf704
theorem joint688 : Cert ws 64 (⟨⟨-20971520,159383552,268435456,50331648⟩,⟨-16777216,163577856,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .d leaf702 joint687
theorem joint689 : Cert ws 64 (⟨⟨-20971520,159383552,268435456,50331648⟩,⟨-16777216,167772160,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .b joint688 leaf705
theorem joint690 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,50331648⟩,⟨-16777216,167772160,268435456,58720256⟩⟩ : Region) (List.range 256) := divideCert .a joint686 joint689
theorem joint691 : Cert ws 64 (⟨⟨-25165824,165675008,268435456,58720256⟩,⟨-20971520,167772160,268435456,62914560⟩⟩ : Region) (List.range 256) := divideCert .a leaf708 leaf709
theorem joint692 : Cert ws 64 (⟨⟨-25165824,163577856,268435456,58720256⟩,⟨-20971520,167772160,268435456,62914560⟩⟩ : Region) (List.range 256) := divideCert .b leaf707 joint691
theorem joint693 : Cert ws 64 (⟨⟨-25165824,163577856,268435456,58720256⟩,⟨-20971520,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint692 leaf710
theorem joint694 : Cert ws 64 (⟨⟨-20971520,163577856,268435456,58720256⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d leaf711 leaf712
theorem joint695 : Cert ws 64 (⟨⟨-25165824,163577856,268435456,58720256⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a joint693 joint694
theorem joint696 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,58720256⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b leaf706 joint695
theorem joint697 : Cert ws 64 (⟨⟨-25165824,159383552,268435456,50331648⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint690 joint696
theorem joint698 : Cert ws 64 (⟨⟨-25165824,150994944,268435456,50331648⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint676 joint697
theorem joint699 : Cert ws 64 (⟨⟨-33554432,150994944,268435456,50331648⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf684 joint698
theorem joint700 : Cert ws 64 (⟨⟨-33554432,150994944,268435456,33554432⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint671 joint699
theorem joint701 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,33554432⟩,⟨-16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint661 joint700
theorem joint702 : Cert ws 64 (⟨⟨-16777216,142606336,268435456,33554432⟩,⟨-12582912,150994944,268435456,41943040⟩⟩ : Region) (List.range 256) := divideCert .b leaf714 leaf715
theorem joint703 : Cert ws 64 (⟨⟨-16777216,142606336,268435456,33554432⟩,⟨-8388608,150994944,268435456,41943040⟩⟩ : Region) (List.range 256) := divideCert .a joint702 leaf716
end MinkowskiProjective.Bounds.Eight
