{
  description = "bald, a fast linker for ELF, Mach-O, PE/COFF and WebAssembly";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    # devShell only: the exact toolchain from rust-toolchain.toml
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    {
      nixpkgs,
      rust-overlay,
      ...
    }:
    let
      inherit (nixpkgs) lib;
      # aarch64-darwin is evaluated (`nix flake check --all-systems`) but has not been built yet.
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
      forAllSystems = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});

      # Only what cargo needs: edits to the flake, docs, scripts or CI don't rebuild the package.
      src = lib.fileset.toSource {
        root = ./.;
        fileset = lib.fileset.unions [
          ./Cargo.toml
          ./Cargo.lock
          ./crates
          ./third-party
          ./LICENSE
        ];
      };
      version = (lib.importTOML ./crates/bald/Cargo.toml).package.version;
      bald-unwrapped =
        pkgs:
        pkgs.callPackage ./nix/package.nix {
          inherit src version;
          llvmPackages = pkgs.llvmPackages_23;
          cargoLock.lockFile = ./Cargo.lock;
        };
    in
    {
      packages = forAllSystems (pkgs: {
        bald-unwrapped = bald-unwrapped pkgs;
      });

      devShells = forAllSystems (
        pkgs:
        let
          rustToolchain = (rust-overlay.lib.mkRustBin { } pkgs).fromRustupToolchainFile ./rust-toolchain.toml;
          inherit (bald-unwrapped pkgs) ltoEnv;
        in
        {
          # Plain mkShell rather than inputsFrom the package, which would put nixpkgs' rustc and
          # cargo on PATH next to the pinned toolchain.
          default = pkgs.mkShell {
            packages = [
              rustToolchain
              (pkgs.callPackage ./nix/uv.nix { })
              pkgs.nodejs
            ];
            # LLVM SDK and C++ compiler for the embedded LTO helper (crates/bald-lto-built).
            # A shellHook, because stdenv's setup overwrites CXX set through `env`.
            shellHook = lib.concatMapAttrsStringSep "\n" (name: value: "export ${name}=${value}") ltoEnv;
          };
        }
      );

      formatter = forAllSystems (pkgs: pkgs.nixfmt-tree);
    };
}
