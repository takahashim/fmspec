# frozen_string_literal: true

module Fmspec
  # `Model#audit` の報告（docs/plans/audit.md）。`check`、`dead_actions`、`reachability`、`vacuity`、`realizability`、`liveness` を一度に実行し、
  # 仕様が意図どおりに働いているかを、重さ別の所見にまとめる。新しい探索はしない。
  #
  # 所見の重さは次のとおり。
  #
  #   :failure     仕様が約束を破っている（反例、評価エラー、到達できると宣言した状態に到達できない、実現できない契約）
  #   :suspicious  仕様が空洞かもしれない（実行できない操作、前提に到達できない含意の不変条件、上限で打ち切られた探索）
  #   :info        状態の数など、読むための情報
  #
  # `ok?` は `:failure` がないこと（`strict: true` なら `:suspicious` もないこと）である。`ok?` は仕様の正しさの保証ではない。
  # 空洞の兆候が見つからなかった、という報告である。
  class Audit
    # 所見。メッセージは、読むときの言語で作る。
    Finding = Struct.new(:severity, :kind, :subject, :text) do
      def message = text.to_s
    end

    SEVERITIES = %i[failure suspicious info].freeze

    attr_reader :model, :check, :reachability, :vacuity, :realizability, :liveness, :dead_actions, :findings

    def initialize(model, strict:, shared:, conditions:)
      @model = model
      @strict = strict
      @findings = []
      run(shared, conditions)
      @findings.freeze
    end

    SEVERITIES.each do |severity|
      define_method(:"#{severity}s") { @findings.select { |f| f.severity == severity } }
    end

    def strict? = @strict

    def ok? = failures.empty? && (!@strict || suspiciouss.empty?)

    def to_h
      { ok: ok?, strict: @strict,
        findings: @findings.map { |f| { severity: f.severity, kind: f.kind, subject: f.subject, message: f.message.to_s } } }
    end

    def to_s
      lines = [ok? ? Messages.t(:"audit.heading_ok") : Messages.t(:"audit.heading_not_ok")]
      SEVERITIES.each do |severity|
        group = @findings.select { |f| f.severity == severity }
        next if group.empty?

        lines << section_heading(severity, group.length)
        group.each { |f| lines << "  - #{f.message}" }
      end
      lines.join("\n")
    end

    def inspect = "#<Fmspec::Audit #{ok? ? 'ok' : 'not ok'} #{failures.length} failures, #{suspiciouss.length} suspicious>"

    private

    def section_heading(severity, count)
      case severity
      when :failure then Messages.t(:"audit.section_failure", count: count)
      when :suspicious then Messages.t(:"audit.section_suspicious", count: count)
      else Messages.t(:"audit.section_info", count: count)
      end
    end

    def add(severity, kind, subject, text)
      @findings << Finding.new(severity, kind, subject, text)
    end

    def run(shared, conditions)
      @check = @model.check(**shared, **conditions)
      audit_check
      @dead_actions = @model.dead_actions(**shared)
      audit_dead_actions
      @reachability = @model.reachability(nil, **shared)
      audit_reachability
      @vacuity = @model.vacuity(**shared)
      audit_vacuity
      @realizability = @model.realizability(nil, **shared)
      audit_realizability
      @liveness = @model.liveness(nil, **shared)
      audit_liveness
      add(:info, :initial_states, nil, Messages.lazy(:"audit.initial_states", count: @model.initial_states.length))
    end

    def check_complete? = @check.verified? || @check.violated? || @check.error?

    def audit_check
      property = property_name(@check.property)
      case @check.status
      when :verified
        add(:info, :states_visited, nil, Messages.lazy(:"audit.states_visited", count: @check.visited_states)) if @check.visited_states
      when :violated then add(:failure, :violation, property, Messages.lazy(:"audit.check_found_a_violation", property: property))
      when :error then add(:failure, :evaluation_error, property, Messages.lazy(:"audit.check_hit_an_evaluation_error", property: property))
      when :inconclusive
        add(:suspicious, :check_incomplete, nil, Messages.lazy(:"audit.check_stopped_before_covering_all_states", reason: @check.reason))
      else add(:failure, :check_failed, nil, Messages.lazy(:"audit.check_ended_with", status: @check.status))
      end
    end

    # 違反した性質の名前。契約なら、操作の名前を添える。
    def property_name(property)
      return property.to_s unless property.is_a?(Hash)

      [property["action"], property["name"]].compact.join(".")
    end

    def audit_dead_actions
      if @dead_actions.nil?
        return unless check_complete? # 探索が上限で終わった理由は、すでに報告している

        add(:suspicious, :dead_actions_unknown, nil, Messages.lazy(:"audit.dead_actions_could_not_be_decided"))
      else
        @dead_actions.each { |name| add(:suspicious, :dead_action, name, Messages.lazy(:"audit.action_is_never_enabled", name: name)) }
      end
    end

    def audit_reachability
      @reachability.each do |name, goal|
        case goal.status
        when :unreachable then add(:failure, :goal_unreachable, name, Messages.lazy(:"audit.reachable_cannot_be_reached", name: name))
        when :error then add(:failure, :goal_error, name, Messages.lazy(:"audit.reachable_hit_an_evaluation_error", name: name))
        when :unknown then add(:suspicious, :goal_unknown, name, Messages.lazy(:"audit.reachable_is_undecided", name: name, reason: goal.reason))
        end
      end
    end

    # 前提に到達できない含意の不変条件。上限で判定できなかったものは、探索の打ち切りとしてすでに報告しているので重ねない。
    def audit_vacuity
      @vacuity.each do |name, premise|
        next unless premise.status == :unreachable

        add(:suspicious, :vacuous_invariant, name, Messages.lazy(:"audit.invariant_premise_is_never_reached", name: name))
      end
    end

    # 実現できない契約。上限で判定できなかったものは、探索の打ち切りとしてすでに報告しているので重ねない。
    def audit_realizability
      @realizability.each do |name, contract|
        case contract.status
        when :unrealizable then add(:failure, :unrealizable_contract, name, Messages.lazy(:"audit.contract_is_unrealizable", name: name))
        when :error
          add(:failure, :realizability_error, name, Messages.lazy(:"audit.realizability_hit_an_evaluation_error", name: name))
        end
      end
    end

    def audit_liveness
      @liveness.each do |name, result|
        case result.status
        when :counterexample then add(:failure, :liveness_counterexample, name, Messages.lazy(:"audit.leads_to_has_a_counterexample", name: name))
        when :unknown then add(:suspicious, :liveness_unknown, name, Messages.lazy(:"audit.leads_to_is_undecided", name: name))
        end
      end
    end
  end
end
