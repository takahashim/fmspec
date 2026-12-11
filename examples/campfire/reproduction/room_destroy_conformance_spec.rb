# frozen_string_literal: true

# room_destroy_conformance_test.rb の RSpec 版。Campfire のアプリケーションの中で、`rspec` で実行する。
# Campfire は Minitest で書かれているので、Gemfile に rspec-core と rspec-expectations を足す（fmspec-rails は rspec-rails を要らない）。
ENV["RAILS_ENV"] ||= "test"
require File.expand_path("config/environment", Dir.pwd)

# fmspec のリポジトリの場所。環境変数 FMSPEC_DIR で指定する（native extension をビルド済みであること）。
FMSPEC_DIR = ENV.fetch("FMSPEC_DIR") { File.expand_path("~/git/fmspec") }
$LOAD_PATH.unshift File.join(FMSPEC_DIR, "lib"), File.join(FMSPEC_DIR, "fmspec-rails/lib")
require "fmspec/rails/rspec"
require File.join(FMSPEC_DIR, "examples/campfire/room_destroy")

# 仕様 examples/campfire/room_destroy.rb（変種 :campfire）と、Campfire の実装との適合性検査。
RSpec.describe "Room destroy conformance (:campfire)" do
  include Fmspec::Rails::RSpec

  let(:spec) { CampfireExamples::RoomDestroy.define(:campfire) }
  let(:emails) { %w[u0@example.com u1@example.com u2@example.com] }

  def build_binding(emails)
    Fmspec::Rails.bind(spec, records: :all, isolation: :deletion, time: false) do
      setup do |c|
        u0, u1 = emails.first(2).each_with_index.map do |email, i|
          c.name(i, User.create!(name: email, email_address: email, password: "secret123456"))
        end
        room = Rooms::Closed.create_for({ name: "Room", creator: u0 }, users: [ u0, u1 ])
        room.messages.create!(creator: u0, body: "hello", client_message_id: "m0")
        c[:room_id] = room.id
      end

      process :destroy do
        step(:read) { |i| i[:stale] = Room.find(i.context[:room_id]) }
        step(:txn) { |i| i[:stale].destroy_later }
        step(:enqueue) { |_i| }
        crash { |_i| }
      end

      process :open_room do
        step(:load) { |i| i[:room] = User.find_by!(email_address: emails[0]).rooms.find(i.context[:room_id]) }
        step(:set_kind) do |i|
          i[:room] = i[:room].becomes!(Rooms::Open)
          i[:grant] = Fmspec::Rails.defer_callback(i[:room], :grant_access_to_all_users)
          i[:room].save!
        end
        step(:grant_all) { |i| i[:grant].release }
      end

      process :join do
        step(:create) do |i|
          i[:user] = User.new(name: "U2", email_address: emails[2], password: "secret123456")
          i[:grant] = Fmspec::Rails.defer_callback(i[:user], :grant_membership_to_open_rooms)
          i[:user].save!
          i.context.name(2, i[:user])
        end
        step(:grant) { |i| i[:grant].release }
      end

      process :job do
        step(:wait) { |_i| }
        step(:delete_messages) { |i| Message.where(room_id: i.context[:room_id]).find_each(&:destroy) }
        step(:delete_room) { |i| Room.find_by(id: i.context[:room_id])&.destroy }
        crash { |_i| }
      end

      observe(:kind) do |c|
        room = Room.find_by(id: c[:room_id])
        c[:kind] = room.open? ? :open : :closed if room
        c[:kind]
      end
      observe(:members) { |c| c.labels(User, Membership.where(room_id: c[:room_id]).pluck(:user_id)) }
      observe(:joined) { |_c| User.exists?(email_address: emails[2]) }
      observe(:messages) { |c| Message.where(room_id: c[:room_id]).count }
      observe(:exists) { |c| Room.exists?(c[:room_id]) }
    end
  end

  # 仕様のモデル検査の反例は、実装でも起きる。
  it "reproduces the counterexample of the spec on the implementation" do
    result = spec.test(build_binding(emails), replay: spec.check.trace)
    expect(result.status).to eq(:model_violation), result.to_s
  end

  # 仕様 :campfire は違反する（モデル検査の反例がある）ので、invariants: [] で、実装との照合を続ける。
  it "agrees with the spec on random schedules" do
    expect(spec).to conform_to(build_binding(emails), cases: 20, steps: 12, invariants: [])
  end
end
