# frozen_string_literal: true

require_relative "fmspec/version"
require_relative "fmspec/messages"
# native extension。Fmspec::Native と Fmspec::InternalError を定義する。
require_relative "fmspec/fmspec"

unless Fmspec::Native.version == Fmspec::VERSION
  raise LoadError, Fmspec::Messages.t(:"fmspec.fmspec_the_native_extension_version_does", version: Fmspec::Native.version, gem_version: Fmspec::VERSION)
end

require_relative "fmspec/dsl"
