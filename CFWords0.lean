import GaussPackets
namespace MinkowskiCF.Certified
def v0x512 : ℕ := 0x1ae761627dceec6f7964a0d692ecfa646e1bbacdbe3aae498b73930c099f3ca0421280cde08c51c2ce51fe92f1f039cb3290d776746fa50a4c1c5462525ebecc1a8ac9a3378e8049324e7b1621049dfeeedfa4131b650ccb2636929bc24386297ec549daa9d4fed33380ae8874359de7b93fcbeb77463eec8a737df580fa65022
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert0x512 : Packet 1026 v0x512 512:=leaf (h:=256) (by decide +kernel)
def v512x1024 : ℕ := 0x1f278a872845b104f6f67df95d895937cc3bcc5e354f1653a56459df33db20cb43a56884a0d381e5d4e1a1b095a33d55ef93e9396e3d29b3c30f77d4711e2547701ba797402c7171fd3c27eea6eaccd7ba48890c525ec86ec667c5e46b371077bb32573ece3d7f27bc210b9dbf184f1ed5badc96e7f8b5fc0ceec5c9189e3e840df4042
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert512x1024 : Packet 1050 v512x1024 512:=leaf (h:=256) (by decide +kernel)
def v1024x1536 : ℕ := 0x7749019c4870ebd901ae07e7d3817345a463ba7d769f86d155a1eac300fb0f726681feb8ca1fb7a835883f5303298e62a4ae438d13a802bb43c6d337f23000b1fc4a686b1b72482ec2af4d96a1e0b2b35dc7247c13a3c77b6d6e11cb22990f81ba2c1efed440eef8a602fd4c12bb65393ebb97a0970053a9b9927ac43e2c16dd2ba66902
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert1024x1536 : Packet 1055 v1024x1536 512:=leaf (h:=256) (by decide +kernel)
def v1536x2048 : ℕ := 0x170650e7b6f5a026865ffc07e17fb733fe8f96c8557a665a50a62980fad3268555e92dcbbeec56c3f301306411518837b5389a88483ee1c0ca3a681016c947f55fd055454f23a8026cee6380eaffc2674e9c5171494d82ba9f17d99682ae9388147b574e6133b8a2f2823ea06ced7f65983c50256c93f8d221fcb60c547cd6b05c6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert1536x2048 : Packet 1037 v1536x2048 512:=leaf (h:=256) (by decide +kernel)
def v2048x2560 : ℕ := 0x536cf8028ead2cb4663f4e6a338bea41f3b05708663e92133f3aab206b5c63bcb2c03d563053adb938361c1897ee8f6de6905a63067d6e6fa3ae13789714b59f36d197641d13594ae2f4fab5a709e97a2668dd13305a1a4252462cb31674e61fce1471a663122a1d7b708db62ca8d1260f8b9f2e627c5138f2ec5156
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert2048x2560 : Packet 992 v2048x2560 512:=leaf (h:=256) (by decide +kernel)
def v2560x3072 : ℕ := 0x1799468623ca5b5c9d5cd5e534210fcda12771f3bc659ba7fc1f5926f167ef5e8eb50837b7b72a159edf49cc6e8b20f88fb96a313c0bb49ebbdf6b893b06ff886d208efcc7cd78270187e63e5c3279352697d418c6a71336fd724aa085e9d6fb0e7939c7f0ec3b328183e580f5820c80849c6154444042c9de9e5128ddce49c2c1b34da6e86
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert2560x3072 : Packet 1066 v2560x3072 512:=leaf (h:=256) (by decide +kernel)
def v3072x3584 : ℕ := 0x26a111fc323523a05f11003f4557ca2645046f975e42531a3a70be7b7486f26cbd94c278afd8a871e7b2470750f5d8d0ab3a626be079de83ac1b3020fcc4baa9b1769a524c7c20309f026b17aa9c9d02bb7a93ceb041f4b9c48ca43eec597c14d2aa3c2e3ae4097e1a7d99a1037ffe6e42c727a841fde5ea8d93858670d712befbb245e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert3072x3584 : Packet 1050 v3072x3584 512:=leaf (h:=256) (by decide +kernel)
def v3584x4096 : ℕ := 0xb5abef69f0c5fb154f53ee7f275c2505ea0733a9ec168b0d5a5bd350e0c58f09641b2456ddf87a1c11970220e707aa6ad25f6dcb107e53e33755c38680236ccdc52b08d593d684ce174514117662d209ca467f9b3c9ec9850063c307c222fdc9c13bc74e67a23f6f9e89fc33d8e0f16e93671aa63df636a0a8489da5f5b9cb91aa2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert3584x4096 : Packet 1036 v3584x4096 512:=leaf (h:=256) (by decide +kernel)
def v4096x4608 : ℕ := 0x1d5a92a800f06b32b80386f3b549114ed3015a95f1a68c58bda7ce5bcb38b838f9416a90eeeb55a7de8e405abd53941ec42ff38a033ad0fcc8a344975c631e423ffa05bb3485c8655da64a70b4eaedf73acbc1f1a029a1e195a9ea5af32e455b2e74fd2af629c4a5cbb5c5dc9641325d640f4df84ca1c283d83b6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert4096x4608 : Packet 979 v4096x4608 512:=leaf (h:=256) (by decide +kernel)
def v4608x5120 : ℕ := 0xf0f816a98ce5716edaaf2384ffbc58676e5bc29fe399816d3e7428795cc907cca6a70409ebdbd367b8b1eb72d7a698e76d30350343c04822da12c04dd76f5abca2be2c982c4ec755cc3b9c775efd221a370b925190a76d796b0b0ee8213470459f60959404e600de625245f905874cca230c4595bd9b32d1882f3cef81db264346
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert4608x5120 : Packet 1035 v4608x5120 512:=leaf (h:=256) (by decide +kernel)
def v5120x5632 : ℕ := 0x1840ffc68d40f70250e8666d1e427e6045ef993c0678f5ed3b9658855ddfaab66d738268d2aa6e080dbd712ec51d5481141b48258253a9acbc0d7e447691b13f87f47d23c6bb894feaabb9d2b1861e2a358ee18cef0a969ee1b8d2092fe31edefc9bd00cf48610ad1c690910886c1f298c0a7d7f133c35ea1e8e2592a2b7e13f3836dcee
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert5120x5632 : Packet 1053 v5120x5632 512:=leaf (h:=256) (by decide +kernel)
def v5632x6144 : ℕ := 0x28a04a9f4a554b601b8953b4cbbf580f7add91de3829beabe9c1f2262b498d396c5d266ff7858a7fc2bd1794159dc262e60196ca44e9dd285c249b6cfd60bc787f7923adfaebbf21c25a05912a03beb6776ef2729f49010fb820b2b025556e78f88e9e400d16b9bd6ed987bcf940787912cb643eb819ecd41c491e385bb107be2c40e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert5632x6144 : Packet 1043 v5632x6144 512:=leaf (h:=256) (by decide +kernel)
def v6144x6656 : ℕ := 0x39d213de31bad7d5c7957c192f48fce8cd21f69d412e3a3587ec074ddce505110bffb0a990f6b5950a0f7a526e81adc33917007b4a3832e4790a8a1c70c3983e9e96be6b6c8e54a60b46d945c918a55e9085ae6f73ca743260f58fc873b13dabe4d532fdcb8d2e64ea5d471973e22866091453652744bfeea47cf122c0a
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert6144x6656 : Packet 1004 v6144x6656 512:=leaf (h:=256) (by decide +kernel)
def v6656x7168 : ℕ := 0x5df7c5753e07b503d4039c98a14dfac793e98937b4d80990a71e5ddcaa61369596b9a7294786912aacd52537a710e02acb1aa4bec27d3f198d7cd058c740bbbd5dca78c19196004c8f79fda175e98002cfd71124ad189824882777d50035a7144a5ba9e2eadeb815a2e4c52029854d86bfa683a96e0b00504b4d1e7e2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert6656x7168 : Packet 995 v6656x7168 512:=leaf (h:=256) (by decide +kernel)
def v7168x7680 : ℕ := 0x368c73edde7265b791d047529421df44443cd706522a5ae21930fc354212f567ca1917f8d032ab5855c884c8d40b09cb85fee0abf14d6864ac5f29309a16a5a170e6ac7b1246f3a68f50b695c79ef69b40af2f80b3d34f81e1834a3c75e2e77416151a3d8ef0c3425c71626d37ac6750491bed2ca296ca7cf7b67173e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert7168x7680 : Packet 996 v7168x7680 512:=leaf (h:=256) (by decide +kernel)
def v7680x8192 : ℕ := 0x623a04583ed949a62e26c855e1ca8455d47d75350f89b247862e286b1c918fa369945af9a8854d8254d6b59cc1ac8ee608297e7a8ba24b4af11c051131d088986a73b6cdaf1189030e0cb068f59a2f4e8c0b61861ade2b4918ca0cf02ee98426f3bd04245247adc1858b1c9d79f91f453d3214595e9c5da48aabe
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert7680x8192 : Packet 985 v7680x8192 512:=leaf (h:=256) (by decide +kernel)
def v8192x8704 : ℕ := 0xafd27f7890c968871662d09eed2271c90dd5ad004f753319ed3062cdbe70df99e1e2cc83dea5a739b869e92fc6303b1cc6e46a011e9e865c3c12fcdb9aae2b7fcedfc84483c66ce13035a1e5f5242be14fb7f53791d6b38464e7ba86b972bf29d6b2080023f45abd98080edd9c471770bd07fc762317a09922cdc9ce7e8be0277e52b2bc395982
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert8192x8704 : Packet 1083 v8192x8704 512:=leaf (h:=256) (by decide +kernel)
def v8704x9216 : ℕ := 0x4487551aee9323f13946df3bb1e1c0fa30d7cb60d6aca570dee4aad59ae22be15a3f7edca1e833671cbff556120ce6e635d998fa2f61465efcac1e7735811f65c4d3b78391a854e36992bd38c85f81d77f292411f9132475e0ec715b96dc330ca2a9926428a1d05f6105177f89514271a5b245af1b884eb5907be304c2836
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert8704x9216 : Packet 1011 v8704x9216 512:=leaf (h:=256) (by decide +kernel)
def v9216x9728 : ℕ := 0x131a9b5e73d0f48ff628e5338bd43d177f92e74ca2302b01115bce3fc4d9c941a8a0d8de643edcba84651cceb12a45991772dcd2ceeda70dd58bb148a82d74242917036aff4d9498b25acf4a9fcf25fd4fb0fea8cb04c780dfda2dbd215c51a3542b8acbd5dc9c3649faffb990b670657f6c7fb122d81215196245e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert9216x9728 : Packet 986 v9216x9728 512:=leaf (h:=256) (by decide +kernel)
def v9728x10240 : ℕ := 0x38bf745025c593e1906ebc48d929e8e2d4cdf2b1c703b645e145a911f806e43d59bd3a8d5a3d1682f4ac6ba4361a292631894498813351315e11824074afafdb501dac703459c4fe621f37625cbac83d50d350432e4aae9a560d81b61142f1e4888b1fda1ae80fe8ebc663658f5799927ded06648cb8312d702220ecea072e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert9728x10240 : Packet 1015 v9728x10240 512:=leaf (h:=256) (by decide +kernel)
def v10240x10752 : ℕ := 0x13a22aeae15861e140e99b6072e3b644fb295d721d26a92e039b62eb02ff3678ffc692aec2abcad23d07f636a82edd1620da8b918a1dc0c28408b90c0b8916e26e2e0590e7e129d64fa1993b671f14e2d3791a9818f7d9c57e33404a1d6014bcb37b94e6aa2d028a73e65a676edd2195e2e9f90ba6e2dd459ac51c5d62
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert10240x10752 : Packet 997 v10240x10752 512:=leaf (h:=256) (by decide +kernel)
def v10752x11264 : ℕ := 0x25e939a4e3a1d796fa9ea6189093f3e9912b9b73dde9da941e5d90424c0c7e58db7952c6a4e7df396a067c5021105aff5566b593bc2a822b19f4b7e88f3fd46baca51efaa94787d7677bebd33f10d030350d84c3cba9a12c9d0676e00206c8e708e5e5689db04a6a2829dee821c18dba8e5d435c52b591ee000ff9941618aa
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert10752x11264 : Packet 1014 v10752x11264 512:=leaf (h:=256) (by decide +kernel)
def v11264x11776 : ℕ := 0x9f942ea4aa9cc67207eb0ba1995e0036fd0e974298c74d2f158d43ce13ccd7becb45013ccfa0ee843fa637c1d1a0900aac0579a3b7412967f751756e4aa1307abe3c84d05cd9f662525e0ecb8a9e7f40eb71850df6c2a0a7f8e6c7f505d28971ace7c23b525bcf0dfe3a3737f35e531e82dc8254f1232f55fdefab02d402dbfaba06
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert11264x11776 : Packet 1040 v11264x11776 512:=leaf (h:=256) (by decide +kernel)
def v11776x12288 : ℕ := 0xbe6476933125a419b8e4e3a615bfbecb00bdefc266edfe1d52799061f58f9b405c0e06db506bce0473f5b3d2a162d4fa2faf9cbe5f06af8b02d079aebe94bfc122fb4f4915f004a817ec673c8d6aced62aadcf78288a60eb4cfb44991b93efa995343990da34de63846ca9d8eea94885bc26ee913575ac31a67f9d699956
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert11776x12288 : Packet 1011 v11776x12288 512:=leaf (h:=256) (by decide +kernel)
def v12288x12800 : ℕ := 0x393fbd2fb2e707807da1722f935cb130cf35eb0714b44fb38325c20a4e67f02919884dfb624222d0240f0ed71cce35c619944b55f7dd82c85dc20ebad5f7c25f2ae16d89e820188075cae7b158a96a05f9f3a7c8627f05bac0e49cbccf6e16e56334ad813a201a96d05bd0163b331a3f86af06c214d07b0d176c442dbd1175460e8b31842
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert12288x12800 : Packet 1058 v12288x12800 512:=leaf (h:=256) (by decide +kernel)
def v12800x13312 : ℕ := 0xfe07b14b0496750fd6317844cac9444c912dbe9694d1e05d734058ae032f789276c5ea1a47713808ef004b0bbc4eaaa4a7665acafe5c4cb016812139a33f3e616e324cc94ecddc1f1a41d08885cc3295e44b06b2dcc0f8fe4b5a3b61a187bc8b5cb86da177ac377330568e3752016d601c07908d8dcd08b42abf90c8a2a266
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert12800x13312 : Packet 1016 v12800x13312 512:=leaf (h:=256) (by decide +kernel)
def v13312x13824 : ℕ := 0x469ded7c72b10c2032ee9b524c0020b0f85185c002665d084fc72e4041a3c7b17cccdd2b879e9a09b3478b78da791ef97ba4613cdce0dd16ac1ee8c8203e714e4e0016e108d1b91da5034f1f68e3c7a6d467eb1f118be86b40f2445b033c353bdecbfd347ec16fbd93ca300a64436ee9e92b0167d27904161b8cd22f90be93b544d7613a39ec3391f392
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert13312x13824 : Packet 1103 v13312x13824 512:=leaf (h:=256) (by decide +kernel)
def v13824x14336 : ℕ := 0x158dd1c2d17236235b2c9f9721df18b76960cd70547695b7f34c3977a5a07f4f93de8af895ae02649f3bb47a81de7dec93547a368e82bd3b7399a8f35581261aad587a9ee0b4b6168dad512c1a7ebdfe56452e63d61438d68039502d795be734f9be0e7514b5019c4e691f3b4184b102de1ad1bee3e783425294c0d6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert13824x14336 : Packet 990 v13824x14336 512:=leaf (h:=256) (by decide +kernel)
def v14336x14848 : ℕ := 0xee47f6cc82ff750223edb931cc63d3c91a8071c195faaee8eb8278d96646e627a5622db9e38aac311a447aba012bc4581e7bd4a3a3cf78989a3427966ce5440d2330caea083a3fbd94b9e6a892ecdea5c34e08a0665014df24e036eb645bc3acad44c97a359d286dc3d05386a371a4be38e1bb64ceac8fddfc485c36f924672
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert14336x14848 : Packet 1023 v14336x14848 512:=leaf (h:=256) (by decide +kernel)
def v14848x15360 : ℕ := 0x244eb600d567b998709ba27b2d4f88d83963070193a2d4144af7182ff6fc1c156b6f9d311ff943f569017282f4b1fd5e9c9dc666c91ef8aec84ca96e555c695491326e2ba973a0caff363267344150810b471b8520e5bdc126f42ea6aa8a19fd4a6dcbf0fb693bf5f72771a029fc540cecb681156d793916b87de4f246
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert14848x15360 : Packet 1002 v14848x15360 512:=leaf (h:=256) (by decide +kernel)
def v15360x15872 : ℕ := 0xc113b6ae2fa026c3285ac54253c709e6165b006f2812d8306aeb9c1571b385131598c44aea247b4f44d1a901116ee2df03887d0f381e0cdc855bbb341849717623a1e74a96ee6e52e2b471463c0c06060681a8c3508b492fba54ca7dffe71ec33be0e638c1868c1584efbdba8d0795e8e813b5e2ef3ac8db4dba0648f4f518ae639e3e
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert15360x15872 : Packet 1048 v15360x15872 512:=leaf (h:=256) (by decide +kernel)
def v15872x16384 : ℕ := 0x17f4f3fdaab266eab9278dbcc7165e61074f5eaeb2efb6392ae9324a8053d641906c23f41f9bceddab5ec4d41e3932de22652f89ec99e6f735e5192ab6dd747b34f7a5ef93c5baa0f85e3b342921db1d8c49a57d3ca209f61bb3027e79c1654267c44d088a0c615044a7b4461a9f4f2c9e500c8492545497760142762
set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem cert15872x16384 : Packet 993 v15872x16384 512:=leaf (h:=256) (by decide +kernel)
def v0x1024 : ℕ := v0x512*2^1050+v512x1024
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x1024 : Packet 2076 v0x1024 1024:=join cert0x512 cert512x1024 (by decide +kernel)
def v1024x2048 : ℕ := v1024x1536*2^1037+v1536x2048
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert1024x2048 : Packet 2092 v1024x2048 1024:=join cert1024x1536 cert1536x2048 (by decide +kernel)
def v0x2048 : ℕ := v0x1024*2^2092+v1024x2048
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x2048 : Packet 4168 v0x2048 2048:=join cert0x1024 cert1024x2048 (by decide +kernel)
def v2048x3072 : ℕ := v2048x2560*2^1066+v2560x3072
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert2048x3072 : Packet 2058 v2048x3072 1024:=join cert2048x2560 cert2560x3072 (by decide +kernel)
def v3072x4096 : ℕ := v3072x3584*2^1036+v3584x4096
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert3072x4096 : Packet 2086 v3072x4096 1024:=join cert3072x3584 cert3584x4096 (by decide +kernel)
def v2048x4096 : ℕ := v2048x3072*2^2086+v3072x4096
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert2048x4096 : Packet 4144 v2048x4096 2048:=join cert2048x3072 cert3072x4096 (by decide +kernel)
def v0x4096 : ℕ := v0x2048*2^4144+v2048x4096
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x4096 : Packet 8312 v0x4096 4096:=join cert0x2048 cert2048x4096 (by decide +kernel)
def v4096x5120 : ℕ := v4096x4608*2^1035+v4608x5120
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert4096x5120 : Packet 2014 v4096x5120 1024:=join cert4096x4608 cert4608x5120 (by decide +kernel)
def v5120x6144 : ℕ := v5120x5632*2^1043+v5632x6144
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert5120x6144 : Packet 2096 v5120x6144 1024:=join cert5120x5632 cert5632x6144 (by decide +kernel)
def v4096x6144 : ℕ := v4096x5120*2^2096+v5120x6144
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert4096x6144 : Packet 4110 v4096x6144 2048:=join cert4096x5120 cert5120x6144 (by decide +kernel)
def v6144x7168 : ℕ := v6144x6656*2^995+v6656x7168
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert6144x7168 : Packet 1999 v6144x7168 1024:=join cert6144x6656 cert6656x7168 (by decide +kernel)
def v7168x8192 : ℕ := v7168x7680*2^985+v7680x8192
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert7168x8192 : Packet 1981 v7168x8192 1024:=join cert7168x7680 cert7680x8192 (by decide +kernel)
def v6144x8192 : ℕ := v6144x7168*2^1981+v7168x8192
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert6144x8192 : Packet 3980 v6144x8192 2048:=join cert6144x7168 cert7168x8192 (by decide +kernel)
def v4096x8192 : ℕ := v4096x6144*2^3980+v6144x8192
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert4096x8192 : Packet 8090 v4096x8192 4096:=join cert4096x6144 cert6144x8192 (by decide +kernel)
def v0x8192 : ℕ := v0x4096*2^8090+v4096x8192
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x8192 : Packet 16402 v0x8192 8192:=join cert0x4096 cert4096x8192 (by decide +kernel)
def v8192x9216 : ℕ := v8192x8704*2^1011+v8704x9216
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert8192x9216 : Packet 2094 v8192x9216 1024:=join cert8192x8704 cert8704x9216 (by decide +kernel)
def v9216x10240 : ℕ := v9216x9728*2^1015+v9728x10240
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert9216x10240 : Packet 2001 v9216x10240 1024:=join cert9216x9728 cert9728x10240 (by decide +kernel)
def v8192x10240 : ℕ := v8192x9216*2^2001+v9216x10240
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert8192x10240 : Packet 4095 v8192x10240 2048:=join cert8192x9216 cert9216x10240 (by decide +kernel)
def v10240x11264 : ℕ := v10240x10752*2^1014+v10752x11264
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert10240x11264 : Packet 2011 v10240x11264 1024:=join cert10240x10752 cert10752x11264 (by decide +kernel)
def v11264x12288 : ℕ := v11264x11776*2^1011+v11776x12288
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert11264x12288 : Packet 2051 v11264x12288 1024:=join cert11264x11776 cert11776x12288 (by decide +kernel)
def v10240x12288 : ℕ := v10240x11264*2^2051+v11264x12288
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert10240x12288 : Packet 4062 v10240x12288 2048:=join cert10240x11264 cert11264x12288 (by decide +kernel)
def v8192x12288 : ℕ := v8192x10240*2^4062+v10240x12288
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert8192x12288 : Packet 8157 v8192x12288 4096:=join cert8192x10240 cert10240x12288 (by decide +kernel)
def v12288x13312 : ℕ := v12288x12800*2^1016+v12800x13312
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert12288x13312 : Packet 2074 v12288x13312 1024:=join cert12288x12800 cert12800x13312 (by decide +kernel)
def v13312x14336 : ℕ := v13312x13824*2^990+v13824x14336
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert13312x14336 : Packet 2093 v13312x14336 1024:=join cert13312x13824 cert13824x14336 (by decide +kernel)
def v12288x14336 : ℕ := v12288x13312*2^2093+v13312x14336
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert12288x14336 : Packet 4167 v12288x14336 2048:=join cert12288x13312 cert13312x14336 (by decide +kernel)
def v14336x15360 : ℕ := v14336x14848*2^1002+v14848x15360
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert14336x15360 : Packet 2025 v14336x15360 1024:=join cert14336x14848 cert14848x15360 (by decide +kernel)
def v15360x16384 : ℕ := v15360x15872*2^993+v15872x16384
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert15360x16384 : Packet 2041 v15360x16384 1024:=join cert15360x15872 cert15872x16384 (by decide +kernel)
def v14336x16384 : ℕ := v14336x15360*2^2041+v15360x16384
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert14336x16384 : Packet 4066 v14336x16384 2048:=join cert14336x15360 cert15360x16384 (by decide +kernel)
def v12288x16384 : ℕ := v12288x14336*2^4066+v14336x16384
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert12288x16384 : Packet 8233 v12288x16384 4096:=join cert12288x14336 cert14336x16384 (by decide +kernel)
def v8192x16384 : ℕ := v8192x12288*2^8233+v12288x16384
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert8192x16384 : Packet 16390 v8192x16384 8192:=join cert8192x12288 cert12288x16384 (by decide +kernel)
def v0x16384 : ℕ := v0x8192*2^16390+v8192x16384
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x16384 : Packet 32792 v0x16384 16384:=join cert0x8192 cert8192x16384 (by decide +kernel)
end MinkowskiCF.Certified
