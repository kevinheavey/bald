# Sourced by Portage after the pilot's bashrc hook.
if [[ ${EBUILD_PHASE:-} == compile ]]; then
    case ${CATEGORY:-}/${PF:-} in
        dev-libs/gmp-6.3.0-r2)
            export MAKEFLAGS='CFLAGS=-O0\ -g\ -pipe\ -std=gnu17 CXXFLAGS=-O0\ -g\ -pipe'
            ;;
        net-misc/pps-tools-1.0.3)
            export MAKEFLAGS='CFLAGS=-O0\ -g\ -pipe\ -Wall\ -D_GNU_SOURCE\ -ggdb\ -fPIC'
            ;;
    esac
fi
