FROM ubuntu:24.04@sha256:561618e2c15bf2397621dd04f96926663a3b5616c189cf7e38db7e82f5c538ea AS base
ENV DEBIAN_FRONTEND=noninteractive WINEPREFIX=/root/wine-prefix
COPY .github/actions/pinned-ubuntu/snapshot .github/actions/pinned-ubuntu/base-packages \
     .github/actions/pinned-ubuntu/prefetch-packages.sh .github/ci-images/install.sh /opt/bald-ci/
# Only the first apt invocation needs the builder's public CA bundle.
RUN --mount=type=secret,id=ca,required=true,mode=0444 bash /opt/bald-ci/install.sh base

# Actions mounts a fresh HOME over /github/home for every job.
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH=/opt/cargo/bin:${PATH}
COPY .github/actions/pinned-ubuntu/rustup.sh rust-toolchain.toml /opt/bald-ci/
RUN cd /opt/bald-ci && RUNNER_TEMP=/tmp bash rustup.sh && rm /tmp/rustup-init && \
    rustup toolchain install && rustup default "$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust-toolchain.toml)"

FROM base AS validation
# Independent downloads let Docker overlap transfer and extraction.
COPY .github/ci-images/wine-packages /opt/bald-ci/
RUN bash /opt/bald-ci/install.sh wine
COPY .github/ci-images/cross-packages /opt/bald-ci/
RUN bash /opt/bald-ci/install.sh cross
COPY .github/ci-images/llvm-packages /opt/bald-ci/
RUN bash /opt/bald-ci/install.sh llvm
COPY .github/ci-images/mingw-packages /opt/bald-ci/
RUN bash /opt/bald-ci/install.sh mingw
